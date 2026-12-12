# Left to Solve — Trusted Mathematical Equivalence Qualification V0.5.1

**7 December 2026 | Local, disposable research only | No issuance or production authorization**

## V0.5.1 correction (8 December 2026)

The returned V0.5 audit summary reports nine real comparisons passed, nine of ten controls passed originally, and ten of ten after reclassification of `forbidden_axiom`. Its status is `PASS_LOCAL_EVIDENCE_RECLASSIFIED_ONLY`, not a fresh successful runner result. This package repairs the original classifier's name-display mismatch: the exact negative control may report `fabricated` or `LTSOutcomeQualification.fabricated`. Both remain forbidden for every positive witness. All other checks and the nine real / ten control witness plan are unchanged. Eight synthetic regression tests cover relative-name reporting, the forbidden allowlist boundary, extra axioms, unrelated namespace, two spellings in one report, wrong theorem and wrong marker. The witness generator and V0.4 baseline archive are unchanged. The protocol is labelled v0.5.1 to identify the revised adapter; do not use the unmodified V0.5 evidence auditor for this new run, since it is pinned to the original parser and test counts. The old evidence must be retained as originally reported.

The attached audit summary does not contain raw witness logs; no independent live kernel execution or authentication is claimed. A new V0.5.1 live pass is not necessary to start designing a **nonposting** registry adapter, but is necessary if we want a fresh corrected-runner pass rather than a reclassification of the earlier evidence. Do not edit the previous result JSON to mark it passed.

## Decision and scope

GO for running the nine predeclared mathematical comparisons and ten independent live Lean controls on a trusted, disposable local checker environment. NO-GO for production integration, automatic credit denial, novelty or significance assertions, contributor-balance changes, and issuance.

V0.4 identified 16 actual hypotheses across four frozen Erdős #1052 reductions. H1, H2 and H3 each have identical text across four branches; H4 differs in each branch. Text matching does not establish mathematical equivalence. This package implements the next local qualification gate, not a production equivalence service. It retains the exact V0.4 ZIP byte-for-byte, verifies all six retained Git blobs and the exact nine candidate pairs, and reruns the 56 previous tests.

## 1. New work and results available now

- 77 offline tests (69 retained plus eight regressions) passed in this research environment. They exercise strict checker-style JSON/axiom parsing, bound markers, exact expected control errors, rejection of wrong/missing reports, incomplete group handling, immutable source/plan checks, real small local Git staging, an independent disposable archive/dependency-copy test, timeout termination and package integrity. The parser tests use synthetic Lean-shaped messages; the Git tests use real local Git commands. The 56 inherited V0.4 tests also passed when rerun.
- All six retained source blobs and the exact nine pairs match the packaged baseline. GitHub inspection recovered the exact frozen `tools/oma_stage.lean` (blob `e0e6064c6c70e6e184a9186571a4a4131bfc128b`) and `tools/check.sh` (blob `6098833f653126b3398d5827a352e3c171291b22`). The live runner checks these again against the user's local frozen Git commit. GitHub intermittently returned HTTP 429; the required source sections were eventually recovered.
- The nine actual Lean comparisons and ten live Lean controls have **not run** in the research container: neither Lean nor Lake is installed here, and the complete local frozen checkout and its pinned formal-conjectures/Mathlib environment are not present. There are no new certified mathematical equivalences or awards. The independently reported 594-test accounting baseline is separate and unchanged.

## 2. Live qualification design

The exact source commit is `7b89561ebeec8b0fd1d224c8a0363128371f9de8` of `lefttosolve2/open-math-agents`. The runner reads the required upstream formal-conjectures revision from that commit's `data/catalog.json`, just as the existing checker does. It requires the already installed matching upstream checkout, its pinned Lake manifest and Git dependency revisions, and the matching installed Lean toolchain. It refuses to guess or switch versions.

The runner creates a private scratch project from the tracked upstream revision, clones/copies the installed dependency cache, and stages the four required reduction modules and their merged-module import closure using the frozen official `tools/oma_stage.lean --git`. A disposable Git object view borrows original objects for **reading only**. All restores and library writes take place in scratch. The runner verifies staged module Git object IDs before and after the build and witnesses, configures the same historical library options as the checker, and builds only the four target modules using Lake. It does not fall back to copying the entire merged library if selective staging fails.

On macOS, live subprocesses use the installed `/usr/bin/sandbox-exec` with networking denied and filesystem writes restricted to the private scratch directory (and `/dev/null`). The runner verifies that an attempted write to a harmless external evidence probe is denied before staging. It passes a scrubbed environment rather than the user's API credentials; it does not fetch, install, dispatch Actions, create commits, use production endpoints or change the original checkout. It compares original tracked checkout state before and after a completed run. The profile is **not a full read-isolation sandbox for arbitrary malicious Lean programs**. Use only a trusted frozen repository and trusted local toolchain/dependency cache. A local pass cannot substitute for authenticated hermetic checker evidence; the actual compiled dependency cache has not been independently rebuilt/attested by this package. The runner logs the pinned dependency revisions, source hashes and local binary hashes. An absent local object, incorrect dependency revision, failed sandbox probe, unsupported manifest layout, failed build or missing environment produces a blocked result, not a pass.

### Nine real witnesses

For each H1/H2/H3, compare A to B, C and D. The runner generates explicit, fully qualified proposition equalities using `_root_.Eq.refl`, rather than proving arbitrary `Iff` statements or relying on the source text. For example:

```lean
-- Schematic: actual names are generated from the pinned plan.
theorem comparison : (A.H1 : Prop) = (B.H1 : Prop) := Eq.refl A.H1
```

Lean must accept this exact term at the exact target. A unique nonce and `#print axioms` output must occur at the expected file and line positions in the JSON stream. The allowlist matches the checker: `propext`, `Classical.choice`, `Quot.sound`. Errors, timeouts, missing/duplicate markers, mismatched theorem names, unexpected messages and forbidden axioms do not establish equivalence. The proof-generation script, exact output and error log hashes, environment and source census are retained. Individual witness commands run separately so failures are recorded without converting them into successful comparisons. No H4 equality or inequality is asserted.

### Ten live controls

| Expected result | Control |
|---|---|
| Equality accepted | Alpha-renamed quantified proposition |
| Equality accepted | Transparent definitional alias |
| Equality accepted | Same namespace proposition compared to itself |
| Exact type mismatch | Identical source text with different namespace meanings |
| Exact type mismatch | Different quantified universe |
| Exact type mismatch | Hidden extra hypothesis |
| Exact type mismatch | One-way implication |
| Exact type mismatch | Two distinct, true propositions |
| Exact type mismatch | Opposite polarity |
| Audit rejection | Kernel accepts a synthetic equality relying on a declared forbidden axiom |

A negative control must fail at the intended equality witness, not because an import, compiler or toolchain failed. The axiom control must be accepted by Lean but rejected by the adapter for the exact synthetic axiom. Controls are separate disposable files, not modifications to the real reduction sources.

## 3. Execute on your Mac — no Codex

Requirements: Python 3.12+, Git, macOS `sandbox-exec`, existing trusted Elan Lean/Lake binaries, exact frozen Git objects, and a prepared formal-conjectures checkout with matching pinned dependency cache. A private copy of the dependency cache may require several GB of temporary storage; the runner attempts APFS clone-copy and falls back to copying. It deliberately does not reuse the existing root project's compiled OMA modules. A build may need to compile uncached upstream modules. No production compute is used.

Extract the package in Downloads, enter your existing `open-math-agents` repository in Terminal, and run:

```bash
python3 ~/Downloads/lts-outcome-equivalence-v0.5.1/run_equivalence.py --repo .
```

The runner looks for `OMA_FC`, `./.oma/formal-conjectures`, then a sibling `formal-conjectures` directory. If you have an existing environment elsewhere, explicitly specify it:

```bash
python3 ~/Downloads/lts-outcome-equivalence-v0.5.1/run_equivalence.py --repo . --fc /path/to/formal-conjectures
```

It locates the pinned executable under the standard `ELAN_HOME` or `~/.elan/toolchains` path. A direct, already installed toolchain binary directory can be supplied with `--lean-bin-dir`. Do not pass Elan shims instead of the actual installed toolchain. To see the required pinned upstream revision without starting Lean or copying the dependency cache:

```bash
python3 ~/Downloads/lts-outcome-equivalence-v0.5.1/run_equivalence.py --repo . --preflight
```

A preflight pass is only a source/package check, not a kernel pass or complete dependency-cache qualification. If the required checkout/cache is missing, prepare that exact pinned environment separately (the frozen project's documented `tools/oma.sh setup` procedure clones the pinned formal-conjectures revision and runs `lake exe cache get`; this may download dependencies, and is not run by this package). Do not use a production writer or pass any secrets. If the setup is needed, use a separate local checkout/cache, with explicit approval for network downloads. If scratch space is constrained, use `--scratch-dir` with an existing parent outside the source and dependency repositories.

The runner creates an `equivalence-results-*` directory in the extracted package (or an existing parent specified by `--output-dir`). It retains `result.json`, each witness, per-witness JSONL/stderr, the staging/build logs and source manifest, plus the 56/77 offline test logs. Scratch databases are not involved; the temporary Lean project is cleaned up. A timeout is a recorded unresolved result, not an equivalence denial. If interrupted externally, report the partial evidence and rerun rather than assuming success.

Expected final status **only if all tests and witnesses pass**:

```
PASS_LOCAL_OUTCOME_EQUIVALENCE_REHEARSAL
```

| Qualification | Count |
|---|---:|
| Inherited offline tests | 56 |
| Offline equivalence tests | 77 |
| Real Lean witness checks | 9 |
| Live Lean controls | 10 |
| Total check target | 152 |

`PASS_PREFLIGHT_ONLY` is not live qualification. `BLOCKED` (exit 2) means a precondition or integrity gate failed. `FAIL_LOCAL_OUTCOME_EQUIVALENCE_REHEARSAL` (exit 1) means at least one of the 19 live cases did not meet its required outcome. Exact partial positive observations remain recorded but are not released into a production registry. Only when all nine real edges and all ten controls pass will the package report a local qualification pass. A complete group has three accepted edges to its representative, and only local propositional conversion has been demonstrated. H4 remains unresolved. Always retain the original independent contributions and histories; equal propositions do not automatically share an economic purpose.

## 4. Next gate after a pass

Design an authenticated typed-expression and equivalence receipt adapter for an existing checker environment. Bind exact declarations, environment/import hashes, original proof artifacts, trusted verdicts, comparison protocol and retention/revocation state. Prove that the relation store cannot mark new mathematical value or issue/deny credit by itself. Start with definitional equality only; use a separate bounded strategy for useful implication and non-definitional equivalence. Compare on a predeclared diverse held-out cohort and measure false candidate matches, unresolved and successful-certificate rates. Measure actual verification overhead and resource contention. Historical scoring and significance calibration remain outstanding.

Keep the contributor-facing rule simple: the same verified mathematical effect is not rewarded twice for the same purpose; new useful mathematics, distinct derivations and applications can earn points under their own published rules. No human selects individual points, no original problem-level scoring cap, no negative award based on missing evidence.

**No production changes. No points issued. No Codex involvement.**
