# Left to Solve — Automated Mathematical Proof Discovery V0.9

**Scope: offline, nonposting development on the exact frozen cohort.** This tool is a working contributor-facing proof-discovery lookup, not a production checker, submission assistant or scoring engine. It makes no claim that an archived target is currently open or that any contributor has been paid, overpaid or underpaid.

## Quick start

Extract this folder anywhere outside the working repository. Python 3.12+ is recommended; the lookup and new tests use only the standard library. Git is required for the optional local checkout check and disposable Git tests. No Lean, Lake, Codex, credentials, service or network request is needed for the lookup.

```sh
python3 discover.py D.H2
python3 discover.py D.H2 --json
python3 discover.py --all --json
```

A lookup accepts the short pilot label, exact full Lean proposition declaration (optionally prefixed with `_root_.`), exact occurrence digest, full problem ID, or exact proof path. A reduction file path alone is ambiguous: select H1–H4. Case is exact. Multiple targets (up to 64) can be requested together. The same canonical target is returned for every exact alias. The source link points at the immutable GitHub commit, not mutable main.

Example: D.H2 returns A.H2 as a historical research lead, with the original recorded credit `@TnzGit`, PR #180935, exact original proof hashes, a reference to `reuse_d`, and the retained axioms. The original source itself is available inside the pinned V0.7 archive nested in the V0.8 baseline. No `.olean` is distributed and no new proof is generated or submitted. The recorded credit is not a determination of sole authorship or first discovery. The historical batch noted an earlier competing submission for D.H2. Its present status is not known.

### Optional local committed snapshot check

```sh
python3 discover.py D.H2 --repo /path/to/open-math-agents --json
```

The local Git root must be at the exact frozen HEAD `7b89561ebeec8b0fd1d224c8a0363128371f9de8`. The tool reads the committed objects of the fourteen retained staged reductions, three historical proof observations (including the original A proof), catalogue and two checker/staging files — twenty unique required committed artifacts. It checks all required Git blob and available SHA-256 bindings. It reports whether the selected proof path exists **at that checked commit**. It does not interpret absence as an open obligation. A different HEAD, missing required blob, corrupt or incompatible object, unreadable checkout, or HEAD movement during the check withholds the proof recommendation. It does not fetch, change branches, inspect working-tree proof edits, refresh an assignment, or check live production state. Git calls are fixed read operations with lazy fetch disabled, credentials excluded and remote protocols denied. This is not a general OS-level sandbox for a hostile Git binary or repository. A locally matching commit cannot establish the validity of today's Lean cache or current checker configuration; fresh authenticated verification is still necessary.

An optional `--suppress-file FILE` accepts a JSON array of unique known evidence IDs, source SHA-256 or occurrence IDs to suppress local suggestions. Values can only restrict; unknown, malformed or unreadable files block the request. Suppressed group members cannot act as transitive bridges. This local overlay is not a durable or authenticated revocation service; the caller must supply it on each invocation. Archived evidence is never treated as an up-to-date withdrawal feed. The immutable audit input remains unchanged.

## Actual frozen result

The complete retained 16-proposition cohort consists of four reductions, each with H1–H4. The three direct transfers from A.H2 were reported successful in V0.8. The discovery projection avoids interpreting each as a new task:

| Status | Occurrences | Meaning |
|---|---:|---|
| `RETAINED_SOURCE_PROOF` | 1 | Original A.H2 proof, compilation and guard recorded |
| `HISTORICAL_TARGET_PROOF_OBSERVED` | 2 | B.H2/C.H2 already have retained proof observations; reuse tested, not a new task |
| `RETAINED_LOCAL_TRANSFER` | 1 | D.H2 has a recorded direct transfer; current availability unknown |
| `RELATIONSHIP_ONLY` | 8 | H1/H3 in four branches: local equality group, no proof-transfer test in this package |
| `UNRESOLVED_RELATIONSHIP` | 4 | H4: no qualified relationship, no assertion of novelty |

A successful local Git path check can additionally report `TARGET_FILE_PRESENT_AT_FROZEN_COMMIT`, which directs attention to an existing proof rather than an apparently vacant obligation. Unmatched and ambiguous queries return an explicit reason, never a new mathematical achievement. No current target state is asserted. Direct local relationships are distinguished from transitive group hints; no transitive hint is promoted to a tested proof transfer. Only A is the locally compiled source in the V0.8 experiment. B/C historical source observations are not silently promoted to new tested proof sources.

## Evidence and authority boundary

The exact V0.8 release is embedded byte-for-byte (`fa04f1d8da924f273774659143fe3f5e435eb6548ab2fb249a9cdd54b43df53e`), including all earlier baselines. The actual user-provided V0.8 execution ZIP is independently pinned (`faadf170e8b9931c550689ae9670a993bfc5e67bf396649072a48eadb3249961`). Each CLI invocation verifies the release manifest, replays the original V0.6 SQLite evidence through the pinned V0.7 auditor, reconstructs the V0.8 plan, checks the exact 48-file census, regenerates nine witnesses, recalculates the recorded classifications from raw JSON messages, checks source and log hashes, verifies the recorded environment commitment and compares the final summary. The proof compiled output is present only as a **reported hash**, not as independently verifiable `.olean` bytes. The fourteen staged sources are recorded in the run; their complete bytes are not in the ZIP. A local Git check can verify those bytes separately. The stored raw logs and digests can be internally consistent without establishing independent kernel execution or authenticated production evidence. Neither the old archive nor a generated report is accepted as new proof authority. No signing keys are used.

`results/evidence-audit.json`, `results/D-H2.json`, `results/all-targets.json`, the benchmark and qualification logs are generated outputs for inspection, not authoritative inputs. A modified input archive fails its fixed pin even if re-zipped or internally resealed. A local developer with control over code and manifest is outside the trust model; this is not a production attestation system.

## Reproduction

```sh
python3 run_qualification.py
```

This runs the 72 new V0.9 tests, including the actual archived evidence replay, malformed/tampered evidence, aliases, out-of-scope targets, direct/inferred relationships, local suppression, and real disposable Git repositories containing synthetic fixtures. It does not rerun Lean. It needs Git but no new Python dependency. Expected status: `PASS_OFFLINE_NONPOSTING_PROOF_DISCOVERY`.

```sh
python3 run_qualification.py --full
```

This also reruns the exact 329 inherited offline checks (V0.4 56, V0.5.1 77, V0.6 61, V0.7 59, V0.8 76). The existing V0.7 signature suite requires the `cryptography` package to be installed; it does not download dependencies. New and inherited counts are kept separate from the ten retained Mac checks. No new live kernel execution occurs in V0.9. The real local frozen Git checkout is not present in the preparation workspace; the optional Git gate is tested with actual disposable Git fixtures, not a fresh inspection of the full LTS tree.

## Next recommended gate

**Bounded authenticated shadow discovery using the existing checker evidence adapter.** Obtain a small authorized sample of real accepted checker receipts, bind each to the exact proof artifact and proposition version, and test discovery against current target/lease state using official read interfaces. Exercise stale/revoked evidence, already-present proofs, unresolved dependencies and competing claims. Retain source attribution. Compare against a baseline with discovery disabled, measuring actual checker/resource cost and discovery usefulness. Do not put an extra synchronous comparison on the mathematical verification critical path. Keep novelty, independent value, valuation, accounting and issuance outside this nonposting gate. The 594-test accounting baseline is not changed by this experiment.

**No production changes. No submissions. No awards. No scoring or credit denial authorized.**
