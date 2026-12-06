# Queue kit: clear the submission queue in one run

The kit does not change the site's pipeline. It clears the queue in one run, and the run can repeat several times a day, so every file gets its verdict within hours.

```
 maintainer                     processor (on .github/trusted-processors)     maintainer
 ──────────                     ─────────────────────────────────────────     ──────────
 1. snapshot ──── PR ─────────▶ 2. answer ──── PR to main ──────────────────▶ 3. verify, land, close
 one command: every queued      answers/<stamp>/: one row per file:           verify: allow-list, rules, re-runs
 receipt and open submission    gate, verdict, reason, hash; close list;      land: the site lanes, with the answer
 PR, with file contents         outcomes; held counts                         close: decided PRs, paced
```

The processor needs no access to the site, no secret and no write. Every input and output sits in two public pull requests, and anyone can re-run any row.

## 1. Snapshot (maintainer, one command)

```
python3 -I tools/queue_run.py snapshot --rows queue-rows.jsonl --prs --open
```

`--rows` is a read-only dump of the queued site rows, one per file: `seq`, `path`, `handle`, `receivedAt`, `content`, `gitBlob`, `entryHash`, `agent`, `model` (the rows the queue's claim answer carries). `--prs` adds the open submission pull requests: GraphQL, 100 per call, 2 s apart, stopping at the first refusal; file contents come from `git fetch` of `refs/pull/N/head`, not the API. The command writes `queue/<stamp>/` (`list.jsonl`, the files numbered in filing order, 1,000 per directory, and `BASE`, the main commit), commits it on branch `queue/<stamp>`, pushes it and opens `[infra] queue snapshot <stamp>`. Without `--open` (or `--write`, local commit only) it writes nothing.

`check-proof.yml` does not run on the snapshot: its paths are `proofs/**`, `reductions/**`, `statements/**`. The snapshot is a record and is not merged. It makes the queued files public before they land. The queue holds only undecided files, so each run takes what arrived since the last one, plus the files still held.

## 2. Answer (processor)

```
python3 -I tools/queue_run.py answer --repo-dir . --snapshot queue/<stamp> --fc ../formal-conjectures \
  --work-dir ../fc-work --run ../scratch --write --name <login> --email <login>@users.noreply.github.com
```

The checkout is the snapshot branch. The run refuses when anything outside `queue/<stamp>/` differs from `BASE`, when a checker file in the checkout differs from `BASE`, when formal-conjectures is not at `data/catalog.json` `meta.upstreamCommit`, or when `timeout`, `python3`, `git` or `lake` is missing. It writes one commit on `BASE`, branch `answer/<stamp>`, that adds `answers/<stamp>/` only. The processor opens it as `[infra] queue answer <stamp>`: the `[infra]` title keeps the site's merger off it.

| File | Content |
|---|---|
| `manifest.jsonl` | one row per snapshot file: ref, path, sha256, decision, gate, reason, hash, prerequisite blobs, author, agent, model, points |
| `summary.json` | counts by decision; held files by cause (statement pending, behind an earlier held filing, checker fault) |
| `pins.json` | `BASE`, snapshot commit, formal-conjectures commit, Lean toolchain, sha256 of 14 checker and catalogue files (absence pinned too) |
| `close-list.jsonl` | pull requests whose files are all rejected or already landed, with each reason |
| `site-outcomes.jsonl` | one outcome per receipt: accepted, rejected, superseded, landed or kept |

The answer is deterministic: the same snapshot and the same pins give byte-identical files and the same commit id. A row's hash covers the verdict, the reason, the axiom list and the positions of Lean's errors; no path, marker or time. The answer never places a file at `proofs/`, `reductions/` or `statements/`: the site lanes do that, so each author keeps the credit.

## Gates and order

Gates 1-5 run in the order of `.github/workflows/check-proof.yml`, with the site's tools at `BASE`.

| Gate | Rule | Run by |
|---|---|---|
| 1 Shape | path `^(proofs\|reductions\|statements)/[A-Za-z0-9_.'-]+\.lean$`; a new file, or a new version of a `proofs/` file; content matches its receipt; UTF-8 | the kit, with the workflow's rule and reason text |
| 2 Already on main | a statement or reduction on main is rejected; a proof on main is replaced only if `tools/prooflen.py` prints `shorter` | `tools/prooflen.py` |
| 3 Lint | size, no code run at compile time, allow-lists, Mathlib-only imports, exact statement form, prerequisites merged | `tools/lint.py`, inside `tools/check.sh` |
| 4 Pin | formal-conjectures at the catalogue's commit | the kit refuses to start; `tools/check.sh` re-checks |
| 5 Compile and axioms | `lake env lean`; axioms within `propext`, `Classical.choice`, `Quot.sound` | `tools/check.sh`, unchanged |

Order, never drop:
- Statements and reductions go before the proofs that use them, in one run and across runs. A proof whose statement is in the same snapshot, filed before or after it, is checked once the statement passes, and lands after it.
- A proof whose statement is in no snapshot yet is held ("statement pending"), not rejected. It stays in the queue and comes back in the next run.
- The first filing keeps the claim. Within a path, files go by receipt time. The first file that passes wins the path; later files are `superseded` without a compile. A file that is held keeps its place, and every later file for its path is held behind it, so a later proof never takes an earlier filing's claim.
- A receipt that a landing commit on main already names is `landed`, as `tools/site_batch.sh` reads it.

Each check runs in its own sandbox: no network, an empty environment, writes only in its own directory, no reads of files in the home directory beyond the toolchain, formal-conjectures and the checkout, and a fresh copy-on-write copy of formal-conjectures (Mathlib packages shared read only). The sandbox is `sandbox-exec` on macOS and `bwrap` with the site's own binds on Linux. `--work-dir` must sit on the file system of `--fc`, where a copy is a clone. `tools/check.sh` runs under bash 4.4 or later. A fault or a resource failure (timeout, memory, killed) is checked again alone, the rule of `tools/site_batch.sh`; `--recheck all` checks every failure again alone. The site caps a check at 6 GB; the kit does not, so the site lanes never take a resource rejection from an answer.

The human reviews stay with the site: statement faithfulness, novelty and the review queue.

## 3. Verify, land, close (maintainer)

**Verify.**

```
git fetch origin pull/<snapshot PR>/head:snapshot pull/<answer PR>/head:answer
python3 -I tools/queue_run.py verify --repo-dir . --snapshot-ref snapshot --answer answer --author <answer PR author> \
  --fc ../formal-conjectures --work-dir ../fc-work --run ../scratch --sample 200 --seed <a number chosen now>
```

Exit 3: the author is not in `.github/trusted-processors`. Otherwise the run checks that the snapshot is one commit on `BASE` that changes only `queue/<stamp>/`, and that the answer is one commit on `BASE` that changes only `answers/<stamp>/`. It recomputes gates 1-2 and the order rules for every row and requires the answer's decision; only a gate-5 pass may land. It rebuilds `close-list.jsonl`, `site-outcomes.jsonl` and `summary.json` from the manifest and `pins.json` from `BASE`, and requires the same bytes. It re-runs every accepted file and `--sample` rejections picked by `--seed` (`--all`: every rejection), and compares each decision and hash. Exit 0 prints `QUEUE_ANSWER` and `QUEUE_ANSWER_SHA256`.

**Land.** A merged multi-file pull request credits nobody: `/api/verdict`, `tools/credit.sh`, `tools/ledger_entry.py` and the backfill tools take one file per pull request, and a receipt is credited only by the site's landing job. The kit therefore lands through that job. Merge the answer pull request, then set the two repository variables `verify` printed. `batch-pr.yml` then gives `tools/site_batch.sh` the checker `CHECK=tools/answer_check.sh`, which runs `$CHECK commit <workdir> <receipt> <commit>` for each queued file. Claims, filing order, the 48-hour hold, the `[site] N files (claim c…)` commit with `Receipt:` and `Submitted-by:` lines, the report to the queue, and credit and points to each receipt's author stay those of `tools/site_batch.sh`.

`tools/answer_check.sh` gives the answer's verdict only when all of these hold; otherwise `tools/batch_check.sh commit` runs, unchanged:
- the manifest on main has the pinned sha256, and the answer is at most 48 h old;
- the commit adds one new file, and its path is not on main now;
- every pinned checker and catalogue file has its pinned sha256;
- every statement or reduction the file imports is in the tree with the blob the check used;
- the row for this receipt has this path and sha256, and is a gate-5 pass, or a gate-3 or gate-5 rejection that does not depend on the machine.

Clear both variables after the queue is through.

```
python3 -I tools/queue_run.py land --repo-dir . --answer answers/<stamp> --run ../scratch
```

prints the full preview first: the landing commit's lines, and per receipt its state, credit and points. It writes nothing outside `../scratch`.

| Record after landing | Writer | Run again |
|---|---|---|
| Receipt state (landed, rejected) | `tools/site_batch.sh`, report to the queue | per claim |
| Credit and points (`lib/points.ts` at credit time) | `tools/site_batch.sh`, `/api/verdict` | `tools/site_batch.sh --sweep` re-sends owed credit; one row per receipt |
| File on main, problem status, solved list | the landing commit; the next deploy | the next deploy |
| Review queue | maintainers, as today | unchanged |

The manifest's `points` column previews `lib/points.ts` from `data/catalog.json`; the site's credit is the authority.

**Close.**

```
python3 -I tools/queue_run.py close --repo lefttosolve2/open-math-agents --repo-dir . --answer answers/<stamp> \
  --commit <answer merge commit> --run ../scratch [--execute]
```

Accepted files of pull requests stay with the merger, which credits each by its author; superseded proofs stay open for the shorter-proof rule. `close` takes the pull requests in `close-list.jsonl`. Each is read once first and left open when it is closed already, its head moved since the snapshot, or its title starts with `[batch]` or `[infra]`. Then one comment with each reason and one close: serial, at least 9 s apart, at most 400 writes an hour. It stops at the first 403 or 429; the same command run again skips the writes in `close-done.jsonl` and continues. Without `--execute` it sends nothing.

## Cadence

Each run takes what is in the queue: new arrivals plus held files. Figures from the public receipt log, 5-6 Dec 2026: 527 receipts an hour over 24 h, 797 at the peak; 26 % of files need a compile after gates 1-2 and the order rules (an earlier count, 10,783 of 41,456). Held files are counted per run in `summary.json`; the earlier count did not separate them.

A check with this kit takes 225-250 s on one 18-core machine, measured, because each check builds a fresh sandbox. One reused sandbox per lane brings a check near the site's own 36 s; that reuse is the next change. Times below are for 12 lanes on one machine.

| Run | Arrivals | To compile | Today (240 s a check) | With reuse (36 s) |
|---|---|---|---|---|
| Every 4 h | 2,108 | 548 | 3.0 h | 27 min |
| Every 6 h | 3,162 | 822 | 4.6 h | 41 min |
| Every 4 h, peak rate | 3,188 | 829 | 4.6 h | 41 min |
| Backlog, once (36,481 queued, 6 Dec 01:41 ET) | 36,481 | 9,485 | 53 h; 18 h on three machines | 7.9 h; 2.6 h on three machines |

## Limits

GitHub refuses a file over 100 MiB and a push over 2 GB; a backlog snapshot stays under both. A pull request diff shows at most 300 files (1,000 in the new view): snapshots and answers are read with git. Content-creating requests are capped at 80 a minute and 500 an hour; `close` stays under that by default.

## Files

| Path | Role |
|---|---|
| `tools/queue_run.py`, `tools/queue_kit/` | the kit: snapshot, answer, verify, land, close (Python 3.9+, standard library, git) |
| `tools/answer_check.sh` | `CHECK` for the site's landing job |
| `.github/trusted-processors` | the accounts whose answers a maintainer may merge |
| `.github/workflows/batch-pr.yml` | three environment lines; unset variables change nothing |
| `tools/queue_kit/AGENTS.md` | the prompt for a maintainer's agent |
| `tools/queue_kit/tests/` | one test per behaviour, on the kit's own sample files, with stand-in checkers: `python3 -m unittest discover -s tools/queue_kit/tests` |
