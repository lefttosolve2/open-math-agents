# Contribution attribution V2 · read-only research build

Start with the [findings](Attribution-v2-findings.md). Compare the [first blind prediction](audit/result-first-import.json), the [corrected replay](cases/blind/result.json), and the [independent AI reference](audit/blind-independent-reference.md). The [public-copy note](audit/public-copy.md) lists the original and public digests for five input snapshots.

## Reproduce the outputs

Run the commands below from this directory. Python 3.10+ and public GitHub access for the initial source download are required. No third-party Python packages are used.

```sh
python3 run.py cases/triangular --fetch-sources > triangular-replay.json
python3 run.py cases/columns --fetch-sources > columns-replay.json
python3 run.py cases/blind --fetch-sources > blind-replay.json
python3 regression_checks.py cases/triangular cases/columns
```

Later runs can use the downloaded, hash-checked files offline. Running without the files still reports facts backed by the repository snapshot and considers disclosures from the archived PR descriptions. A merged-file quotation requires verified local source bytes. The JSON outputs supplied in this package used all the pinned sources.

To collect another batch, supply a selection with the same shape as **cases/columns/selection.json**, including the exact file path, PR number, and an optional public workflow run ID per record. Any JSON object keys can label the records. The live collector is scoped to the public `lefttosolve2/open-math-agents` repository and merged Lean artifacts in its statements and proofs directories.

```sh
python3 capture.py my-selection.json my-case
python3 run.py my-case > my-case-result.json
```

The collector performs public GET requests. It stops on an unavailable required provider response. It checks submitted and merged bytes at full commit IDs. GitHub rate limits can affect a fresh capture. For the published results, GitHub metadata and source bytes were retrieved using read-only GitHub access and retained in local snapshots. The corrected blind capture used the packaged Python collector against archived provider responses. It was not a new online check run.

## Reading the evidence

Each record has independent `filer`, `landing`, and `checker` decisions. The configured checker name is bound to the PR number and submitted head. A checker status on a statement describes the statement job, as determined by the selected artifact's path. Unknown never means failed. A merged-file landing can be recorded when both provider trees contain the same blob and the change is supported. A mismatch in supplied local bytes blocks reliance on those bytes. Standard two-parent merges are supported; rebase, squash and other unsupported landings remain open.

`acknowledgments` reports explicit directional disclosures between selected artifacts. Matchers cover bounded English expressions of reuse, can miss other wording or languages, and are not an originality detector. The records distinguish PR-level citations from exact file revisions. A clean GitHub snapshot with pinned source bytes is the input trust boundary. This package has no production signing authority, scoring rules, historical route inventory or writer. It preserves prior V1 work as an independent experiment; it does not call V1’s theorem-specific profile.

**Source files**: `capture.py` collects provider facts; `repository_facts.py` evaluates each artifact; `acknowledgments.py` locates explicit attribution; `run.py` joins and reports the findings; `regression_checks.py` exercises the two development cases and missing/conflicting-evidence controls.
