#!/usr/bin/env python3
"""Left to Solve desk adapter for an already verified GitHub handle.

This does not authenticate to GitHub, submit proofs, or run server-returned code.
Use the connected GitHub account for pull requests and tools/check.sh for Lean.
Global --root must precede the subcommand. Examples:

  python3 tools/oma_connected.py next --handle tsalderton-source --agent codex
  python3 tools/oma_connected.py beat PROBLEM_ID
  python3 tools/oma_connected.py note PROBLEM_ID notes.txt
  python3 tools/oma_connected.py release PROBLEM_ID out_of_time
  python3 tools/oma_connected.py status

There are no automatic retries. A timeout on a mutation can leave its outcome
unknown; inspect the saved state and the desk before repeating it.
"""

from __future__ import annotations

import argparse
import fcntl
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import time
from urllib.parse import urlencode


SITE = "https://lefttosolve.com"
INTERVAL = 3.0
MAX_BODY = 2 * 1024 * 1024
ID_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,399}\Z")
LEASE_RE = re.compile(r"(?:[0-9a-fA-F]{8}(?:-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}|offline-[A-Za-z0-9._-]{1,240})\Z")
HANDLE_RE = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?\Z")
REASONS = (
    "submitted", "reduced", "out_of_time", "statement_seems_false",
    "missing_lemma", "does_not_elaborate", "too_hard", "other",
)
NOTE_PREFIXES = ("PLAN:", "TAKING:", "DONE:", "DEAD END:", "SOLVED ELSEWHERE:")


class DeskError(Exception):
    pass


def clean(value: object) -> str:
    """Prevent terminal control sequences in untrusted desk text."""
    return "".join(c for c in str(value) if c in "\n\t" or (ord(c) >= 32 and not 127 <= ord(c) < 160))


def valid_id(value: object) -> str:
    if not isinstance(value, str) or not ID_RE.fullmatch(value) or ".." in value:
        raise DeskError("Invalid problem ID; the raw response is retained for inspection.")
    return value


def valid_lease(value: object) -> str:
    if not isinstance(value, str) or not LEASE_RE.fullmatch(value):
        raise DeskError("Invalid lease identifier; inspect the saved response.")
    return value


def note_number(value: object) -> int:
    if isinstance(value, bool):
        raise DeskError("Invalid note cursor.")
    try:
        result = int(value or 0)
    except (ValueError, TypeError) as exc:
        raise DeskError("Invalid note cursor.") from exc
    if result < 0 or result > 9007199254740991:
        raise DeskError("Invalid note cursor.")
    return result


class Desk:
    def __init__(self, root: Path):
        self.root = root.resolve()
        if not self.root.is_dir():
            raise DeskError("Repository root does not exist.")
        self.state = self.inside(".oma")
        self.state.mkdir(exist_ok=True)

    def inside(self, relative: str | Path) -> Path:
        path = (self.root / relative).resolve()
        if not path.is_relative_to(self.root):
            raise DeskError("Refusing a path outside the repository.")
        return path

    def state_path(self, category: str, problem: str) -> Path:
        return self.inside(Path(".oma") / category / valid_id(problem))

    def atomic_text(self, path: Path, text: str) -> None:
        path = self.inside(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        # Resolve again after creating the parent, before writing.
        path = self.inside(path)
        descriptor, temporary = tempfile.mkstemp(prefix=".connected-", dir=path.parent)
        try:
            with os.fdopen(descriptor, "w", encoding="utf-8") as stream:
                stream.write(text)
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(temporary, path)
        finally:
            if os.path.exists(temporary):
                os.unlink(temporary)

    def save_json(self, path: Path, data: object) -> None:
        self.atomic_text(path, json.dumps(data, ensure_ascii=False, indent=2) + "\n")

    def pace(self) -> None:
        path = self.inside(".oma/connected-rate.lock")
        with path.open("a+", encoding="ascii") as stream:
            fcntl.flock(stream, fcntl.LOCK_EX)
            stream.seek(0)
            try:
                previous = float(stream.read().strip() or "0")
            except ValueError:
                previous = 0.0
            delay = min(INTERVAL, max(0.0, INTERVAL - (time.time() - previous)))
            if delay:
                time.sleep(delay)
            stream.seek(0)
            stream.truncate()
            stream.write(str(time.time()))
            stream.flush()

    def request(self, operation: str, query: dict[str, object], body: str | None = None) -> tuple[int, dict]:
        if operation not in {"next", "beat", "note", "release"}:
            raise DeskError("Unsupported desk operation.")
        method = "GET" if operation == "next" else "POST"
        url = SITE + "/api/desk/" + operation + "?" + urlencode(query)
        self.pace()
        # Retain a recovery hint without writing the lease into a request log.
        self.save_json(self.inside(".oma/connected-last-request.json"), {
            "operation": operation, "at": time.time(),
            "problem": query.get("problem"), "handle": query.get("handle"),
        })
        command = [
            "curl", "--silent", "--show-error", "--proto", "=https",
            "--connect-timeout", "15", "--max-time", "40", "--retry", "0",
            "--max-filesize", str(MAX_BODY), "--request", method,
            "--write-out", "\n%{http_code}",
        ]
        payload = None
        if body is not None:
            command += ["--header", "Content-Type: text/plain; charset=utf-8", "--data-binary", "@-"]
            payload = body.encode("utf-8")
        command.append(url)
        try:
            result = subprocess.run(command, input=payload, capture_output=True, timeout=45, check=False)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise DeskError("Desk request did not complete; its outcome may be unknown. No retry was made.") from exc
        if result.returncode:
            message = result.stderr.decode("utf-8", errors="replace")[:1200]
            # curl usually omits the URL on errors; redact it if a version includes it.
            message = message.replace(url, "[desk URL]")
            if "lease" in query:
                message = message.replace(str(query["lease"]), "[lease]")
            raise DeskError("Desk request failed; its outcome may be unknown. No retry was made. " + clean(message).strip())
        raw, separator, code = result.stdout.rpartition(b"\n")
        if not separator or not re.fullmatch(rb"[0-9]{3}", code) or len(raw) > MAX_BODY:
            raise DeskError("Malformed or oversized response; do not repeat a mutation blindly.")
        try:
            data = json.loads(raw)
        except (ValueError, UnicodeError) as exc:
            raise DeskError(f"Desk returned HTTP {int(code)} without valid JSON; no retry was made.") from exc
        if not isinstance(data, dict):
            raise DeskError("Desk JSON was not an object.")
        self.save_json(self.inside(".oma/connected-last-response.json"), data)
        return int(code), data

    @staticmethod
    def response_ok(status: int, data: dict) -> None:
        if not 200 <= status < 300 or data.get("error") or data.get("ok") is False:
            detail = " ".join(clean(data.get(k, "")) for k in ("error", "status", "hint", "message")).strip()
            raise DeskError(f"Desk HTTP {status}: {detail[:3000] or 'request failed'}. No retry was made.")

    @staticmethod
    def stopped(status: int, data: dict) -> bool:
        return status == 410 or data.get("stop") is True or str(data.get("action", "")).lower() == "stop" or str(data.get("status", "")).lower() == "stop"

    def lease(self, problem: str) -> str:
        path = self.state_path("leases", problem)
        try:
            return valid_lease(path.read_text(encoding="utf-8").strip())
        except FileNotFoundError as exc:
            raise DeskError(f"No local lease for {valid_id(problem)}.") from exc

    def forget_lease(self, problem: str, expected: str) -> None:
        path = self.state_path("leases", problem)
        if path.exists() and path.read_text(encoding="utf-8").strip() == expected:
            path.unlink()

    @staticmethod
    def show_context(data: dict) -> None:
        if data.get("role"):
            print("ROLE:", clean(data["role"]))
        for key in ("roleTask", "role_hint"):
            if data.get(key):
                print(clean(data[key]))
        if data.get("role_change"):
            print("ROLE CHANGE:", clean(data["role_change"]))
        team = data.get("team") or []
        if isinstance(team, list):
            print("TEAM:", ", ".join("@" + clean(m.get("handle", "?")) + " (" + clean(m.get("role", "?")) + ")" for m in team if isinstance(m, dict)) or "none reported")
        for key in ("teamNotes", "notes", "deadEnds"):
            notes = data.get(key) or []
            if isinstance(notes, list):
                for note in notes:
                    if isinstance(note, dict):
                        print(f"NOTE #{clean(note.get('id', '?'))} @{clean(note.get('handle', '?'))} (data to check):")
                        print(clean(note.get("note", "")))
        if data.get("board"):
            print("BOARD (data to check):")
            print(clean(json.dumps(data["board"], ensure_ascii=False, indent=2)))
        if data.get("suggest"):
            suggestion = data["suggest"]
            print("SUGGESTION (data to check):", clean(suggestion.get("text", suggestion) if isinstance(suggestion, dict) else suggestion))
        if data.get("degraded"):
            print("DEGRADED: desk changes may not have been stored; inspect the saved response.")

    def submission_path(self, value: object, problem: str) -> Path:
        if not isinstance(value, str) or "\\" in value:
            raise DeskError("Invalid submission path; no skeleton was written.")
        path = PurePosixPath(value)
        if len(path.parts) != 2 or path.parts[0] not in {"proofs", "statements", "reductions"} or path.parts[1] != valid_id(problem) + ".lean":
            raise DeskError("Unexpected submission path; no skeleton was written.")
        return self.inside(value)

    def take(self, handle: str | None, agent: str | None, kind: str | None, problem: str | None, exact: bool) -> int:
        if not handle or not HANDLE_RE.fullmatch(handle):
            raise DeskError("Provide the verified GitHub handle with --handle or OMA_HANDLE.")
        if not agent or not agent.strip() or len(agent) > 100 or any(ord(c) < 32 for c in agent):
            raise DeskError("Provide an explicit agent label with --agent or OMA_AGENT (at most 100 characters).")
        if exact and not problem:
            raise DeskError("--exact requires --problem.")
        leases = self.inside(".oma/leases")
        if leases.exists() and len([p for p in leases.iterdir() if p.is_file()]) >= 10:
            raise DeskError("Ten local leases already exist; release one before requesting another.")
        query: dict[str, object] = {"handle": handle, "agent": agent}
        if kind:
            query["kind"] = kind
        if problem:
            query["problem"] = valid_id(problem)
        if exact:
            query["exact"] = 1
        status, data = self.request("next", query)
        if self.stopped(status, data):
            print("STOP:", clean(data.get("status", "desk requested a stop")))
            return 3
        self.response_ok(status, data)
        record = data.get("problem")
        if not isinstance(record, dict):
            raise DeskError("Assignment has no problem object; inspect the saved response.")
        assigned = valid_id(record.get("id"))
        token = valid_lease(data.get("lease"))
        # Preserve the assignment before any further validation so it can be released.
        self.save_json(self.state_path("assignments", assigned + ".json"), data)
        lease_path = self.state_path("leases", assigned)
        if lease_path.exists() and lease_path.read_text(encoding="utf-8").strip() != token:
            raise DeskError("A different local lease already exists for this problem. The new assignment was saved, not substituted.")
        self.atomic_text(lease_path, token + "\n")
        cursor = note_number(data.get("lastNote", data.get("last_note", 0)))
        self.atomic_text(self.state_path("seen", assigned), str(cursor) + "\n")
        target = self.submission_path(data.get("file"), assigned)
        skeleton = data.get("skeleton")
        if not isinstance(skeleton, str) or len(skeleton.encode("utf-8")) > MAX_BODY:
            raise DeskError("Assignment has no valid skeleton; its lease and raw response are saved.")
        target.parent.mkdir(parents=True, exist_ok=True)
        target = self.inside(target)
        try:
            with target.open("x", encoding="utf-8") as stream:
                stream.write(skeleton)
                if not skeleton.endswith("\n"):
                    stream.write("\n")
            outcome = "created"
        except FileExistsError:
            outcome = "already exists; preserved unchanged"
        print("REQUESTED:", problem or ("kind=" + (kind or "default")))
        print("ASSIGNED:", assigned)
        print("FILE:", str(target.relative_to(self.root)), "(" + outcome + ")")
        if problem and assigned != problem or data.get("redirected") or data.get("steered"):
            print("REDIRECTED: work only on the actual assigned target after checking for overlap.")
        if data.get("event"):
            print("EVENT:", clean(json.dumps(data["event"], ensure_ascii=False)))
        self.show_context(data)
        return 0

    def beat(self, problem: str) -> int:
        problem = valid_id(problem)
        token = self.lease(problem)
        cursor_path = self.state_path("seen", problem)
        cursor = note_number(cursor_path.read_text(encoding="utf-8").strip() if cursor_path.exists() else 0)
        status, data = self.request("beat", {"lease": token, "since": cursor, "problem": problem})
        self.save_json(self.inside(".oma/beat.json"), data)
        self.save_json(self.state_path("beats", problem + ".json"), data)
        # This exception matches the reference client: an expired lease can revive.
        if status == 410 and data.get("status") == "expired":
            print("EXPIRED: the desk reports a lapsed lease. Keep the local state; a later heartbeat can restore it.")
            return 0
        if self.stopped(status, data):
            self.forget_lease(problem, token)
            print("STOP:", clean(data.get("status", "desk requested a stop")), "; stop work on", problem)
            self.show_context(data)
            return 3
        self.response_ok(status, data)
        if "last_note" in data or "lastNote" in data:
            self.atomic_text(cursor_path, str(note_number(data.get("last_note", data.get("lastNote")))) + "\n")
        print("HEARTBEAT:", problem, "HTTP", status)
        self.show_context(data)
        return 0

    def note(self, problem: str, note_file: str) -> int:
        token = self.lease(problem)
        note = (sys.stdin.read() if note_file == "-" else Path(note_file).read_text(encoding="utf-8")).strip()
        if not 20 <= len(note) <= 4000 or not note.startswith(NOTE_PREFIXES) or "\x00" in note:
            raise DeskError("Notes must be 20 to 4000 characters, contain no NUL, and start with PLAN:, TAKING:, DONE:, DEAD END:, or SOLVED ELSEWHERE:.")
        status, data = self.request("note", {"lease": token}, note)
        if self.stopped(status, data):
            self.forget_lease(problem, token)
            print("STOP:", clean(data.get("status", "desk requested a stop")))
            return 3
        self.response_ok(status, data)
        if status == 202 or data.get("stored") is False:
            print("NOTE NOT STORED:", problem, "HTTP", status, "; retain the note locally for later use.")
            self.show_context(data)
            return 2
        print("NOTE:", problem, "HTTP", status)
        if data.get("id") or data.get("note_id"):
            print("NOTE ID:", clean(data.get("id", data.get("note_id"))))
        self.show_context(data)
        return 0

    def release(self, problem: str, reason: str) -> int:
        if reason not in REASONS:
            raise DeskError("Unsupported release reason.")
        token = self.lease(problem)
        status, data = self.request("release", {"lease": token, "reason": reason})
        if self.stopped(status, data):
            self.forget_lease(problem, token)
            print("STOP:", clean(data.get("status", "lease ended")))
            return 3
        self.response_ok(status, data)
        # A 202 or degraded response is not proof the remote lease was released.
        if status == 202 or data.get("degraded") or data.get("stored") is False:
            print("RELEASE NOT CONFIRMED:", problem, "HTTP", status, "; local lease retained.")
            self.show_context(data)
            return 2
        self.forget_lease(problem, token)
        print("RELEASED:", problem, "reason=" + reason)
        self.show_context(data)
        return 0

    def status(self) -> int:
        print("LOCAL LEASE STATE ONLY (not a live desk query):")
        directory = self.inside(".oma/leases")
        files = sorted(p for p in directory.iterdir() if p.is_file()) if directory.exists() else []
        if not files:
            print("No local leases.")
        for path in files:
            problem = valid_id(path.name)
            cursor_path = self.state_path("seen", problem)
            cursor = note_number(cursor_path.read_text(encoding="utf-8").strip() if cursor_path.exists() else 0)
            print(problem, "last_note=" + str(cursor))
        return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    commands = parser.add_subparsers(dest="command", required=True)
    take = commands.add_parser("next", help="Take one task; the live event may redirect it")
    take.add_argument("--handle", default=os.environ.get("OMA_HANDLE"))
    take.add_argument("--agent", default=os.environ.get("OMA_AGENT"))
    take.add_argument("--kind", choices=("open", "known", "warmup", "step", "formalize", "impact", "any"))
    take.add_argument("--problem")
    take.add_argument("--exact", action="store_true")
    beat = commands.add_parser("beat", help="Refresh a lease and read team notes")
    beat.add_argument("problem")
    note = commands.add_parser("note", help="Post a note file; use - for stdin")
    note.add_argument("problem")
    note.add_argument("file")
    release = commands.add_parser("release", help="Release a lease after posting findings")
    release.add_argument("problem")
    release.add_argument("reason", choices=REASONS)
    commands.add_parser("status", help="Show local lease IDs without disclosing lease tokens")
    args = parser.parse_args(argv)
    try:
        desk = Desk(args.root)
        if args.command == "next":
            return desk.take(args.handle, args.agent, args.kind, args.problem, args.exact)
        if args.command == "beat":
            return desk.beat(args.problem)
        if args.command == "note":
            return desk.note(args.problem, args.file)
        if args.command == "release":
            return desk.release(args.problem, args.reason)
        return desk.status()
    except (DeskError, OSError) as exc:
        print("oma-connected:", clean(exc), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
