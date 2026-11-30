# Independent audit: 27 graph helpers verified

**Verdict: PASS.** The authentic hosted artifact binds the reviewed 27 helper declarations and 27 independent full-type guards to an actual Lean compilation with exit code zero. This review independently retrieved GitHub run, job, artifact, committed-source, guard, driver, workflow, and pinned public dependency metadata, then checked the downloaded archive and every required report. It performed no additional Lean run or remote mutation.

## Authentic run and artifact

- [Run 46383504069, attempt 1](https://github.com/tharunekam/open-math-agents/actions/runs/46383504069), job **141728028379**: completed successfully.
- Exact source commit: [`1d6779ac0d6a8e668b874c0cb2668d9688c6db13`](https://github.com/tharunekam/open-math-agents/commit/1d6779ac0d6a8e668b874c0cb2668d9688c6db13).
- Artifact **15360390609**: **39,207 bytes**, SHA-256 `1cb3425405952e78d03c1b008b21e173471c4ca97ed18c7cde1f27a6237f27c0`. The local archive exactly matches the digest and size independently reported by authenticated GitHub metadata.
- All 15 archive members are unique regular files with safe names, pass ZIP integrity checks, and match the extracted bytes. All 14 entries of `SHA256SUMS` verify; the checksum file is also bound by the archive digest.

## Exact compiled inputs

| Input | Bytes | SHA-256 |
|---|---:|---|
| `Source.lean` | 51,658 | `92794f519daca340efd6fdbdd291167af3020db512c163a242d3c45ef387efac` |
| `Guard.lean` | 15,847 | `4d634eeccd45b84ea8a9c1fd1707b0ad495db84ea398dd15ea88d09113db8053` |
| `Combined.lean` | 72,042 | `1458c553a1e06eabb03d768613c4543f53b613ce916c19b59f6401f08b74f37f` |

The source, guard, manifest, checker driver, and workflow match their independently fetched committed Git blobs. The artifact source and guard equal the locally reviewed controller inputs. The 19,959-byte first-stage source prefix remains unchanged, with SHA-256 `1450ef0ca3a539369ca418b0f908b619ee33d7e9f856964cd4f6a7703bf64a99`.

The combined file was independently reconstructed as source, one newline, guard, one newline, then exactly 54 `#print axioms` commands in manifest order. The reconstructed bytes, recorded input digest, and compiler invocation digest all agree. `invocation.json` records `lake env lean` on this exact combined file with **exit code 0**. The authenticated compilation step and final verdict step both succeeded.

## Dependency and report audit

The before/after environment records are byte-identical. Lean is **4.33.1**, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`. All nine package revisions match the separately retrieved public `lake-manifest.json` at dependency-host commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The inspected, hash-bound driver checks each dependency checkout revision and tracked-source cleanliness before and after compilation.

An independent parse of the actual `proof.log` found **all 54 expected reports exactly once, in manifest order**, and reproduced the result file's complete axiom map. `MathFleetColorCover.identificationGraph_adj_iff` and its guard are axiom-free. Every other report uses only the permitted axioms `propext`, `Classical.choice`, and `Quot.sound`. No report contains `sorryAx`, and no compiler error appears. The 13 diagnostics are unused-variable warnings; compilation completed successfully.

## Scope of the verdict

The evidence establishes kernel checking of the 27 named generic helper declarations and their 27 explicit type guards. It does not constitute an exact catalogue submission, official catalogue-checker acceptance, parent-conjecture closure, or worker/target ownership. Those scope fields are explicitly false in the actual result.

`INDEPENDENT_REVIEW.json` contains the 32 successful checks, exact file hashes, environment, and all 54 independently parsed reports. `INDEPENDENT_RETRIEVAL_BINDINGS.json` records sanitized source URLs and authenticated metadata bindings. No extra compiler run or optional testing is needed to complete this evidence audit.

