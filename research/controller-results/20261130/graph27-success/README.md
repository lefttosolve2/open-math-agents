# Verified graph helpers: final hosted evidence

All **27 helper lemmas and 27 independent full-type guards** passed the
actual hosted Lean check. PR #53 merged the exact checked source and guards.
This directory preserves selected evidence and two independent artifact audits.

| Item | Identity or result |
| --- | --- |
| Checked commit | `1d6779ac0d6a8e668b874c0cb2668d9688c6db13` |
| Lean run | [46383504069](https://github.com/tharunekam/open-math-agents/actions/runs/46383504069), attempt 1 |
| Job | `141728028379`, successful; actual compiler exit 0 |
| Repository tests | [46383513549](https://github.com/tharunekam/open-math-agents/actions/runs/46383513549), successful |
| Merge | [PR #53](https://github.com/tharunekam/open-math-agents/pull/53), commit `b93a7be5ef40895427fc122814ebf77d0d504e55` |
| Artifact | `15360390609`, 39,207 bytes |
| Archive SHA256 | `1cb3425405952e78d03c1b008b21e173471c4ca97ed18c7cde1f27a6237f27c0` |
| Source SHA256 | `92794f519daca340efd6fdbdd291167af3020db512c163a242d3c45ef387efac` |
| Guard SHA256 | `4d634eeccd45b84ea8a9c1fd1707b0ad495db84ea398dd15ea88d09113db8053` |
| Combined SHA256 | `1458c553a1e06eabb03d768613c4543f53b613ce916c19b59f6401f08b74f37f`, 72,042 bytes |

The independently reconstructed input equals the actual compiled input.
All 54 expected reports occur exactly once in manifest order. The adjacency
definition theorem and its guard are axiom-free; the other 52 use only
`propext`, `Classical.choice`, and `Quot.sound`. There is no `sorryAx` or
compiler error. Lean 4.33.1 and every pinned dependency are unchanged between
the before/after records.

The theorems preserve independent color-cover counts under independent
blowups and isolated vertices; normalize explicitly assumed minimum-cost
pairs; and, under a separate minimum-vertex-order hypothesis, force
three-edge paths and five-cycles. Their precise types are in the
[checked source](https://github.com/tharunekam/open-math-agents/blob/1d6779ac0d6a8e668b874c0cb2668d9688c6db13/research/controller-checks/graph-blowup/Source.lean)
and [independent guards](https://github.com/tharunekam/open-math-agents/blob/1d6779ac0d6a8e668b874c0cb2668d9688c6db13/research/controller-checks/graph-blowup/Guard.lean).

`result.json`, `proof.log`, `invocation.json`, `inputs.json`, and the
environment records are actual artifact bytes. `ARCHIVE_SHA256SUMS.txt`
is the original archive's full checksum inventory; this directory stores
selected files, while the exact source and guard remain in the linked
immutable repository commit. `INDEPENDENT_REVIEW.md` and its JSON companion
contain the separate authenticated audit. `MERGE_READBACK.json` records the
final source and guard identities at the merge commit.

These are helper results with explicit hypotheses. They do not establish
catalogue acceptance or close the remaining parent conjectures. The actual
earlier failed runs remain under `normalization-attempt-one` and
`graph27-attempt-one` beside this directory.
