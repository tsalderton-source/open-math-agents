"""Offline safety checks. No test sends a network request."""

import contextlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location("connected_client", Path(__file__).resolve().parents[1] / "tools" / "oma_connected.py")
client = importlib.util.module_from_spec(spec)
spec.loader.exec_module(client)

PROBLEM = "Example.example.R1.H2"
LEASE = "01234567-89ab-cdef-0123-456789abcdef"
OTHER_LEASE = "01234567-89ab-cdef-0123-456789abcdee"


class DeskSafetyTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.desk = client.Desk(self.root)
        self.stdout = io.StringIO()
        self.capture = contextlib.redirect_stdout(self.stdout)
        self.capture.__enter__()

    def tearDown(self):
        self.capture.__exit__(None, None, None)
        self.temporary.cleanup()

    def seed_lease(self):
        self.desk.atomic_text(self.desk.state_path("leases", PROBLEM), LEASE + "\n")

    def assignment(self, **updates):
        data = {
            "problem": {"id": PROBLEM}, "lease": LEASE,
            "file": "proofs/" + PROBLEM + ".lean",
            "skeleton": "import Mathlib\ntheorem OMA.solution : True := by trivial\n",
            "lastNote": 17, "role": "helper", "teamNotes": [],
        }
        data.update(updates)
        return data

    def test_existing_proof_is_preserved_and_redirect_is_visible(self):
        target = self.root / "proofs" / (PROBLEM + ".lean")
        target.parent.mkdir()
        target.write_text("original proof\n")
        with mock.patch.object(self.desk, "request", return_value=(200, self.assignment())):
            self.assertEqual(self.desk.take("tsalderton-source", "codex", None, "Another.problem", True), 0)
        self.assertEqual(target.read_text(), "original proof\n")
        self.assertEqual(self.desk.lease(PROBLEM), LEASE)
        self.assertEqual((self.root / ".oma/seen" / PROBLEM).read_text().strip(), "17")
        self.assertIn("REDIRECTED:", self.stdout.getvalue())
        self.assertTrue((self.root / ".oma/assignments" / (PROBLEM + ".json")).exists())

    def test_traversal_is_rejected_but_lease_is_kept_for_recovery(self):
        data = self.assignment(file="proofs/../../escape.lean")
        with mock.patch.object(self.desk, "request", return_value=(200, data)):
            with self.assertRaises(client.DeskError):
                self.desk.take("tsalderton-source", "codex", None, None, False)
        self.assertEqual(self.desk.lease(PROBLEM), LEASE)
        self.assertFalse((self.root / "proofs").exists())

    def test_symlink_escape_is_rejected(self):
        with tempfile.TemporaryDirectory() as outside:
            (self.root / "proofs").symlink_to(outside, target_is_directory=True)
            with mock.patch.object(self.desk, "request", return_value=(200, self.assignment())):
                with self.assertRaises(client.DeskError):
                    self.desk.take("tsalderton-source", "codex", None, None, False)
            self.assertEqual(list(Path(outside).iterdir()), [])

    def test_different_existing_lease_is_not_overwritten(self):
        self.seed_lease()
        with mock.patch.object(self.desk, "request", return_value=(200, self.assignment(lease=OTHER_LEASE))):
            with self.assertRaises(client.DeskError):
                self.desk.take("tsalderton-source", "codex", None, None, False)
        self.assertEqual(self.desk.lease(PROBLEM), LEASE)
        raw = json.loads((self.root / ".oma/assignments" / (PROBLEM + ".json")).read_text())
        self.assertEqual(raw["lease"], OTHER_LEASE)

    def test_stop_removes_only_the_lease(self):
        self.seed_lease()
        proof = self.root / "proofs" / (PROBLEM + ".lean")
        proof.parent.mkdir()
        proof.write_text("preserve this work")
        with mock.patch.object(self.desk, "request", return_value=(410, {"status": "settled", "stop": True})):
            self.assertEqual(self.desk.beat(PROBLEM), 3)
        self.assertFalse((self.root / ".oma/leases" / PROBLEM).exists())
        self.assertEqual(proof.read_text(), "preserve this work")
        self.assertIn("STOP:", self.stdout.getvalue())

    def test_expired_lease_matches_reference_recovery_behavior(self):
        self.seed_lease()
        with mock.patch.object(self.desk, "request", return_value=(410, {"status": "expired", "stop": True})):
            self.assertEqual(self.desk.beat(PROBLEM), 0)
        self.assertEqual(self.desk.lease(PROBLEM), LEASE)
        self.assertIn("EXPIRED:", self.stdout.getvalue())

    def test_unconfirmed_release_retains_state(self):
        self.seed_lease()
        with mock.patch.object(self.desk, "request", return_value=(202, {"accepted": True, "stored": False, "degraded": True})):
            self.assertEqual(self.desk.release(PROBLEM, "out_of_time"), 2)
        self.assertEqual(self.desk.lease(PROBLEM), LEASE)

    def test_confirmed_release_clears_local_state(self):
        self.seed_lease()
        with mock.patch.object(self.desk, "request", return_value=(200, {"ok": True})):
            self.assertEqual(self.desk.release(PROBLEM, "out_of_time"), 0)
        self.assertFalse((self.root / ".oma/leases" / PROBLEM).exists())

    def test_invalid_note_makes_no_request(self):
        self.seed_lease()
        note = self.root / "note.txt"
        note.write_text("too short")
        with mock.patch.object(self.desk, "request") as request:
            with self.assertRaises(client.DeskError):
                self.desk.note(PROBLEM, str(note))
            request.assert_not_called()

    def test_transport_preserves_note_as_stdin_and_never_uses_a_shell(self):
        payload = "PLAN: literal $(not_a_command) and `not_a_command` remain text."
        response = subprocess.CompletedProcess([], 0, b'{"ok":true}\n200', b"")
        with mock.patch.object(self.desk, "pace"), mock.patch.object(client.subprocess, "run", return_value=response) as run:
            status, data = self.desk.request("note", {"lease": LEASE}, payload)
        self.assertEqual((status, data), (200, {"ok": True}))
        args, kwargs = run.call_args
        self.assertIsInstance(args[0], list)
        self.assertEqual(kwargs["input"], payload.encode())
        self.assertFalse(kwargs.get("shell", False))
        self.assertNotIn(payload, args[0])
        self.assertIn("@-", args[0])

    def test_transport_does_not_retry_a_timeout(self):
        with mock.patch.object(self.desk, "pace"), mock.patch.object(client.subprocess, "run", side_effect=subprocess.TimeoutExpired("curl", 45)) as run:
            with self.assertRaisesRegex(client.DeskError, "outcome may be unknown"):
                self.desk.request("next", {"handle": "tsalderton-source", "agent": "codex"})
            self.assertEqual(run.call_count, 1)

    def test_status_is_local_and_does_not_show_lease_token(self):
        self.seed_lease()
        with mock.patch.object(self.desk, "request") as request:
            self.assertEqual(self.desk.status(), 0)
            request.assert_not_called()
        self.assertIn(PROBLEM, self.stdout.getvalue())
        self.assertNotIn(LEASE, self.stdout.getvalue())


if __name__ == "__main__":
    unittest.main(verbosity=2)
