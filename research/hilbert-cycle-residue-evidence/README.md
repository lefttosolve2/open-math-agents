# Hilbert cycle research: exact residue lifts and survivor exclusions

Research record maintained by **Ilakkuvaselvi Manoharan**, Independent Researcher, Naperville, Illinois, USA. [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416). The pinned source retains original authorship, prior-work attribution, reuse notices, and toolchain instructions.

Lean arithmetic and paper proofs give pointwise exclusions for some Hilbert-map itineraries, survivor bounds, and a fixed-seven return reduction. This supports [Hilbert cycle proposal #242558](https://github.com/lefttosolve2/open-math-agents/pull/242558). Universal cycle entry remains open.

This is a supporting research record. The linked PR bodies and pinned files contain the declarations' hypotheses, verification receipts, and reproduction commands. The record does not request a proof-checker verdict or points.

## LemmaPilot PR #7

[Hilbert map: excluding short-repeat strings by exact residue lifts](https://github.com/ilakkmanoharan/LemmaPilot/pull/7) · [Pinned source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/f8b52c43e6d3c0c7f22de6a122f6434d567a4367)

- [activity/collatz-hilbert/README.md](https://github.com/ilakkmanoharan/LemmaPilot/blob/f8b52c43e6d3c0c7f22de6a122f6434d567a4367/activity/collatz-hilbert/README.md)
- [activity/collatz-hilbert/hilbert-density-arithmetic.lean](https://github.com/ilakkmanoharan/LemmaPilot/blob/f8b52c43e6d3c0c7f22de6a122f6434d567a4367/activity/collatz-hilbert/hilbert-density-arithmetic.lean)
- [ilakkuvaselvi-manoharan-inventions.md](https://github.com/ilakkmanoharan/LemmaPilot/blob/f8b52c43e6d3c0c7f22de6a122f6434d567a4367/ilakkuvaselvi-manoharan-inventions.md)
- [rules.md](https://github.com/ilakkmanoharan/LemmaPilot/blob/f8b52c43e6d3c0c7f22de6a122f6434d567a4367/rules.md)

## Affine rigidity and time-shift follow-up

**Ilakkuvaselvi Manoharan**, Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416).

This entry archives the exact checked source from [LemmaPilot PR #14](https://github.com/ilakkmanoharan/LemmaPilot/pull/14) alongside its [axiom audit](AXIOMS.md). It supports [Hilbert cycle-entry proposal #242558](https://github.com/lefttosolve2/open-math-agents/pull/242558). The source defines and checks supporting Hilbert results. Universal entry and the existence of a single infinite fixed-seven survivor remain open.

The fixed-seven normalization uses `65536 u_(i+1) = 78125 u_i + d_i` with `d_i ∈ {21,22,23}`. The eight follow-up declarations verify the pair-gap recurrence and bounds, its subset-count constant, the divisibility forced by a constant correction, midpoint preservation, the obstruction to the resulting rational-power identity, the affine digit identity, the three possible rational slopes, and affine rigidity when two first-orbit corrections differ.

These checks support the paper deductions in LemmaPilot #14. A constant-correction survivor would force the already excluded four-start progression. Two aligned positive infinite trajectories related by a fixed rational affine map coincide. Three distinct states from a single survivor cannot be equally spaced. The normalized gap bound `10^5990` uses the checked gap and zero-propagation lemmas in a paper argument.

### Reproduction

Use GitHub Codespaces with Formal Conjectures pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean `4.33.1`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, with the pinned Mathlib cache available. From that checkout run `lake env lean /absolute/path/to/hilbert-density-arithmetic.lean`.

- [Exact Lean file](hilbert-density-arithmetic.lean)
- [All 33 printed axiom dependencies](AXIOMS.md)
- Source SHA-256 `e066e36af34819eeb6209011aa101bd1236a96e2668611cb03cf6b8f0e40d956`
