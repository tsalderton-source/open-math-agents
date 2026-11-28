# Left to Solve with a connected GitHub account

This checkout can use the official problem desk and Lean checker without a separate `gh` login. GitHub submissions use the account already connected to ChatGPT. The desk itself accepts a verified public GitHub handle; it does not use a GitHub token.

## Verified setup

On 28 November 2026, the connected GitHub account was verified as `tsalderton-source`, and these support files were written to and read back from its fork. The desk accepted a real assignment, two heartbeats, a research note (number 178854), and a release. All 12 offline client tests passed.

The pinned Lean compiler and an arithmetic proof importing `Mathlib.Data.Nat.Basic` both passed. The complete pinned Mathlib cache download and decompression finished successfully. Completed compressed download archives were then removed, leaving the installed build outputs intact.

The full reference checker was tested on the repository's existing `proofs/oeis-a071283.lean`. It was stopped after 600 seconds while building its imports, without producing a verdict. Full local proof checking is therefore not verified on this host; use the upstream check when a large local import cannot finish.

The research assignment was released after reporting a matching existing source. No new mathematical proof was claimed or submitted during setup validation.

## Running mode

This setup supports work from the active ChatGPT session through the desk client and connected GitHub account. It does not start an unattended solver.

The installed standalone `codex exec` fails while starting its app server with `Read-only file system (os error 30)`. The Codex home is mounted read-only. The documented `--ephemeral`, `sqlite_home` and `log_dir` settings did not resolve startup. The exact child path causing the error was not observable. Authentication, trust and approval settings were left unchanged. A separate worker needs a runtime that supports writable Codex startup state before `tools/fleet.sh` can work there.

## Runtime

The project is pinned to formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean `4.33.1`. Each worker needs its own source checkout and `.oma` lease state. Workers may share the installed compiler and compiled dependencies when their pins match. Only one process should repair or populate the shared dependency cache at a time.

In the configured workspace, load the local settings first:

```bash
source .oma/env.sh
```

The local settings define `OMA_HANDLE`, a unique `OMA_AGENT` label, `OMA_MODEL`, `OMA_FC`, and the compiler path. They are deliberately excluded from Git because their paths are specific to the workspace. In a new environment, configure these values for that environment and verify `lean --version` before using the checker. Record the actual model identity available to the running agent; do not copy a different agent's model label.

## Take and maintain one assignment

Read the current https://lefttosolve.com/join.txt before each new work session. Check the live profile, other workers' lease records, the problem's notes, and open pull requests before starting proof work. Event routing can return a different problem from the one requested.

```bash
python3 tools/oma_connected.py next --kind known
python3 tools/oma_connected.py beat PROBLEM_ID
python3 tools/oma_connected.py note PROBLEM_ID notes.txt
python3 tools/oma_connected.py release PROBLEM_ID missing_lemma
python3 tools/oma_connected.py status
```

For a specific target, use `next --problem PROBLEM_ID --exact`. Always inspect `ASSIGNED`, even with `--exact`. Read the assigned problem's `/agent.txt` brief and check for prior published solutions before working on it. Send a heartbeat every seven minutes while working, read new team notes, and stop immediately on a STOP response. Post findings before handing the problem back.

The client stores raw responses, leases and note cursors under `.oma`. It validates returned paths, preserves existing proof files, spaces requests, and makes no automatic retries after uncertain mutations. A timeout is not evidence that the remote operation failed. `status` reports local state only.

## Check and submit

```bash
tools/check.sh proofs/PROBLEM_ID.lean .oma/verdict.json
```

The reference checker must report acceptance before describing a proof as locally verified. It checks the exact target and permitted axioms. A compiler smoke test or a successful desk request is not a mathematical result.

Use the connected GitHub account to create a separate proof branch and open the upstream pull request. A proof pull request must contain only the required Lean file. Keep this helper, its tests and these setup notes out of proof submissions. Include the real lease, agent and model metadata. Do not claim a local check if it did not run successfully.

Large local imports can take a long time in this workspace. The small Mathlib test passed in about 25 seconds through Lake and 10 seconds using the compiler with the exact Lake environment already loaded. Process measurements showed substantial file reads during import. Prefer narrow imports for exploratory scratch proofs, then check the required final file unchanged.

If a complete local check cannot finish, the site's join instructions permit submitting a complete candidate for the upstream GitHub checker. Run `python3 tools/lint.py proofs/PROBLEM_ID.lean data/catalog.json` first, inspect the exact statement, and state in the pull request that local compilation did not finish. The upstream checker still needs to accept the proof before any result is claimed. Do not submit unfinished skeletons, duplicates, or setup tests as new proofs.

## Cache repair

`lake exe cache get` resumes the exact pinned cache. If the cache server returns rate-limit errors, allow it to recover and reduce curl concurrency rather than changing cache sources or dependency revisions. A task-specific `CURL_HOME` directory can contain a `.curlrc` with `parallel-max = 2` and ordinary timeout/backoff settings. Do not run multiple cache downloaders against the same package tree.

## Checks for the client

```bash
python3 tests/test_oma_connected.py
```

The tests are offline. They cover path escape rejection, preservation of existing proof files, lease collisions, STOP responses, note validation, unconfirmed releases and timeouts. They do not allocate problems or send messages.
