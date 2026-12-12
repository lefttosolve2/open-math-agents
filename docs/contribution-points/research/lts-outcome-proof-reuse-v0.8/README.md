# Left to Solve — Actual Mathematical Proof-Reuse Qualification V0.8

**Status: offline preparation passed; live Lean qualification pending.** This is a fixed, nonposting, read-only local experiment. It does not submit proofs, certify production evidence, decide novelty or value, deny prior credit, or award points.

## Why this experiment

V0.6 retained nine direct local definitional-conversion witnesses in three groups (H1–H3 across four Erdős #1052 branches). V0.7 re-audited the actual user-provided SQLite evidence (73 retained files, exact replay, unchanged database) and found three frozen H2 proof candidates. Their source logic matched after replacing target identifiers. The recorded PR and commit provide historical observations, not an authenticated checker receipt, proof of first discovery, sole authorship or settlement. The D.H2 lookup is a research candidate only; the batch reported a competing submission. No current unresolved-status claim is made.

The V0.8 experiment selects A.H2, which has a direct retained relationship to D.H2, and uses the original proof **without any proof-script rewriting**. It first compiles the original source bytes under a private module filename. The resulting original `OMA.solution` is then referenced as a term in another declaration with the exact target type. The original source credit (`@TnzGit`, PR #180935) and immutable source lineage are retained in the plan and generated witness comments. B.H2 and C.H2 are positive comparison controls; D.H2 is the primary target. H4 remains unresolved and is never tested as a reusable outcome.

Exact frozen repository: `lefttosolve2/open-math-agents` at `7b89561ebeec8b0fd1d224c8a0363128371f9de8`. Formal-conjectures pin: `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (also checked against the frozen catalogue). Original source SHA-256: `6f3504505adb2814afe84ed65031fbe163dd0324eebd057afe8f331225916bf5`; Git blob: `2fbc86eaa268bc8c9910f023da2b151a347cd8e2`.

Source: https://github.com/lefttosolve2/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R3.H2.lean

Batch evidence: https://github.com/lefttosolve2/open-math-agents/pull/180935#issuecomment-7461850074

## Exact live qualification plan

One source compilation followed by nine independent witnesses:

| Check | Expected |
|---|---|
| Compile unchanged A.H2 into a private `.olean` module | Successful exact-byte compilation |
| `source_guard` | Exact A.H2 type; allowed axiom closure |
| `equality_a_d` | Explicit `Eq.refl` on original and target propositions |
| `reuse_b` | Exact B.H2 proved using `_root_.OMA.solution` |
| `reuse_c` | Exact C.H2 proved using `_root_.OMA.solution` |
| `reuse_d` | Exact D.H2 proved using `_root_.OMA.solution` |
| `wrong_h1` | Exact type-mismatch rejection |
| `wrong_h3` | Exact type-mismatch rejection |
| `wrong_polarity` | Exact type-mismatch rejection |
| `forbidden_axiom` | Kernel elaboration may succeed; axiom audit must reject the fabricated axiom |

All transfer witnesses use a direct reference to the original compiled theorem, not an independent copied tactic script, proof search or assumed equality. A separate exact type guard audits source dependencies. The axiom allowlist is unchanged: `propext`, `Classical.choice`, `Quot.sound`. The fabricated control recognizes only its two expected display spellings, and neither spelling is allowed for a positive witness. Nonzero exit status, timeout, malformed messages, missing/duplicate nonce or reports, wrong source positions, wrong theorem, and unexpected axioms cannot pass a positive check. Negative mismatch controls require the exact witness-line error, rather than accepting generic failure. The generated filename changes the original source's private module identity; its source bytes and public theorem name do not change. This is a fresh local proof check, not a reconstruction of historical execution.

## Run on your Mac — no Codex

Extract this ZIP into Downloads. From Terminal in the existing repository directory (the same one used for V0.5), run:

```bash
python3 ~/Downloads/lts-outcome-proof-reuse-v0.8/run_reuse.py --repo .
```

If needed, supply `--fc /path/to/formal-conjectures` or `--lean-bin-dir /path/to/pinned/toolchain/bin`. The previous `.oma/formal-conjectures` path is discovered automatically. Python 3.12+ and the existing pinned Lean/Lake and dependency cache are required. No extra Python dependencies are required for the V0.8 live runner. Nothing downloads automatically. The local macOS sandbox denies network access and external writes to build subprocesses. Existing source and dependency checkouts are preserved; the exact V0.5.1 staging code creates a disposable frozen import closure and a private copy of pinned dependencies. Temporary build space must be available; `--scratch-dir` can select an existing parent directory outside either checkout. No production service is contacted.

The runner reruns the **76 new offline tests**, re-audits the actual registry, checks the exact frozen sources, stages/builds four reduction modules, compiles the unchanged proof, and executes the nine witnesses. It records source and compiled artifact hashes, checker/staging pins, dependency revisions, toolchain hashes, timings, attribution and raw JSON messages. It checks the original tracked checkout state and source/compiled artifact consistency. The cached toolchain and dependency outputs are assumed locally trustworthy, as in V0.5; this is not an independently authenticated worker. A local pass requires all ten live checks, not just a successful source compilation or a successful equality witness. Expected status: `PASS_LOCAL_NONPOSTING_PROOF_REUSE` (exit 0). An offline-only pass is not equivalent. A missing environment or build failure produces `BLOCKED` (exit 2); failed completed witness qualification produces `FAIL_LOCAL_PROOF_REUSE` (exit 1). The runner does not update the V0.6 registry or sign receipts.

Please share the full `proof-reuse-results-*` directory as a ZIP after the live run, including `result.json`, `plan.json`, `actual-audit.json`, `staged-sources.json`, original source, witnesses, JSONL and stderr logs. The recorded wall times are single-run diagnostic measurements, not controlled throughput or CPU-saving benchmarks. No proof should be submitted to Left to Solve based on this experiment.

## Offline qualification performed

The exact V0.7 archive (SHA-256 `9bbaa8ab77295fbea7d9ab8de28e04570d395a461b9e396b778f52f284c809d7`) is embedded unchanged; V0.6, V0.5.1 and V0.4 are retained within it. In the preparation workspace, the original 253-test V0.7 qualification was independently rerun from an extracted archive with its existing `cryptography` dependency. The 76 new V0.8 tests cover actual retained evidence re-audit, frozen source checks, fixed transfer plan, witness construction, strict JSON/audit parsing, both forbidden-axiom spellings, source and target qualification gates, and four mocked process-controller scenarios. The actual evidence tests use the user's retained database. Parser and controller execution tests use synthetic messages, not new Lean output. The 329 combined offline checks passed in the preparation workspace. The Mac live runner reruns the 76 new tests (not all 253 inherited checks) and re-audits the pinned baseline, so it requires no new cryptography dependency. To repeat only the new checks and registry re-audit:

```bash
python3 run_reuse.py --offline
```

Expected `PASS_OFFLINE_PROOF_REUSE_PREPARATION_ONLY`. The preparation environment has no Lean/Lake and no macOS sandbox, so the ten live checks have not been executed. A blocked live-run attempt is retained separately. Production authenticated checker integration, trust key custody, scope/novelty assessment, contributor attribution resolution, existing credit reconciliation, and load qualification remain distinct future gates.
