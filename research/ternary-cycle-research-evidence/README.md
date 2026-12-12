# Ternary seven-cycle research: cycle evidence and expanding block complexity

Research record maintained by **Ilakkuvaselvi Manoharan**, Independent Researcher, Naperville, Illinois, USA. [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416). The pinned source retains original authorship, prior-work attribution, reuse notices, and toolchain instructions.

A verified period-seven orbit, descent equivalence, finite audits, an expanding-itinerary complexity bound, and a reduction to a restricted 4/3 ceiling problem. These results support [proposal #241198](https://github.com/lefttosolve2/open-math-agents/pull/241198). Universal cycle entry remains open. The later exit-phase work has a separate [research PR #250974](https://github.com/lefttosolve2/open-math-agents/pull/250974).

This is a supporting research record. The linked PR bodies and pinned files contain the declarations' hypotheses, verification receipts, and reproduction commands. The record does not request a proof-checker verdict or points.

## LemmaPilot PR #5

[Add Lean and Rust evidence for the Ternary Seven-Cycle](https://github.com/ilakkmanoharan/LemmaPilot/pull/5) · [Pinned source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/b317a9eb7fb5526cb924aac680caa21d61295cce)

- [README.md](https://github.com/ilakkmanoharan/LemmaPilot/blob/b317a9eb7fb5526cb924aac680caa21d61295cce/README.md)
- [activity/collatz-ternary-seven-cycle/CollatzMaps.lean](https://github.com/ilakkmanoharan/LemmaPilot/blob/b317a9eb7fb5526cb924aac680caa21d61295cce/activity/collatz-ternary-seven-cycle/CollatzMaps.lean)
- [activity/collatz-ternary-seven-cycle/README.md](https://github.com/ilakkmanoharan/LemmaPilot/blob/b317a9eb7fb5526cb924aac680caa21d61295cce/activity/collatz-ternary-seven-cycle/README.md)
- [activity/collatz-ternary-seven-cycle/TernarySevenCycle.lean](https://github.com/ilakkmanoharan/LemmaPilot/blob/b317a9eb7fb5526cb924aac680caa21d61295cce/activity/collatz-ternary-seven-cycle/TernarySevenCycle.lean)
- [activity/collatz-ternary-seven-cycle/check.sh](https://github.com/ilakkmanoharan/LemmaPilot/blob/b317a9eb7fb5526cb924aac680caa21d61295cce/activity/collatz-ternary-seven-cycle/check.sh)

## LemmaPilot PR #8

[Bound block complexity of all-expanding ternary itineraries](https://github.com/ilakkmanoharan/LemmaPilot/pull/8) · [Pinned source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/c4f65c6d53cb44d7ebba3f73423b1ee10b64cc93)

- [activity/collatz-ternary-expanding-blocks/README.md](https://github.com/ilakkmanoharan/LemmaPilot/blob/c4f65c6d53cb44d7ebba3f73423b1ee10b64cc93/activity/collatz-ternary-expanding-blocks/README.md)
- [activity/collatz-ternary-expanding-blocks/TernaryExactStopping.lean](https://github.com/ilakkmanoharan/LemmaPilot/blob/c4f65c6d53cb44d7ebba3f73423b1ee10b64cc93/activity/collatz-ternary-expanding-blocks/TernaryExactStopping.lean)
- [activity/collatz-ternary-expanding-blocks/TernaryExpandingBlocks.lean](https://github.com/ilakkmanoharan/LemmaPilot/blob/c4f65c6d53cb44d7ebba3f73423b1ee10b64cc93/activity/collatz-ternary-expanding-blocks/TernaryExpandingBlocks.lean)
- [activity/collatz-ternary-expanding-blocks/TernaryPairedCeiling.lean](https://github.com/ilakkmanoharan/LemmaPilot/blob/c4f65c6d53cb44d7ebba3f73423b1ee10b64cc93/activity/collatz-ternary-expanding-blocks/TernaryPairedCeiling.lean)
- [activity/collatz-ternary-expanding-blocks/exact-stopping.md](https://github.com/ilakkmanoharan/LemmaPilot/blob/c4f65c6d53cb44d7ebba3f73423b1ee10b64cc93/activity/collatz-ternary-expanding-blocks/exact-stopping.md)
- [activity/collatz-ternary-expanding-blocks/paired-ceiling.md](https://github.com/ilakkmanoharan/LemmaPilot/blob/c4f65c6d53cb44d7ebba3f73423b1ee10b64cc93/activity/collatz-ternary-expanding-blocks/paired-ceiling.md)

## LemmaPilot PR #11

[Verified least-period-seven theorem and reproduction record](https://github.com/ilakkmanoharan/LemmaPilot/pull/11) · [Pinned theorem record](https://github.com/ilakkmanoharan/LemmaPilot/blob/89a6b5cb6ae4cd35862d4a55b6b788396e90f7e1/activity/ternary-seven-cycle-least-period/README.md) · [Pinned Lean proof](https://github.com/ilakkmanoharan/LemmaPilot/blob/b317a9eb7fb5526cb924aac680caa21d61295cce/activity/collatz-ternary-seven-cycle/TernarySevenCycle.lean). Lean 4.33.1 reports propext and Quot.sound for least period and no axioms for the separate trace theorem.

## Reproduced formal evidence and axiom reports

The [PR #8 evidence bundle](pr8/) copies all nine files byte for byte from the pinned LemmaPilot commit above. Its four Lean modules contain 15 theorem declarations. [AXIOMS.md](AXIOMS.md) records the GitHub Codespaces recheck, declaration-level axiom output, and source hashes.

The separate December 10 follow-up proves that a hypothetical surviving positive 4/3 orbit has signed fractional errors with every finite segment sum strictly between −1 and 1. See the [signed-error research note](signed-errors.md) and [Lean arithmetic](TernarySignedErrors.lean). Universal termination and the classical Collatz conjecture remain open.
