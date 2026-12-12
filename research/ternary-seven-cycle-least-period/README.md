# Ternary seven-cycle least period

Ilakkuvaselvi Manoharan · Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

On December 10, 2026, Lean 4.33.1 in GitHub Codespaces verified `LemmaPilot.Collatz.ternary_least_period`. The orbit from 4 first returns to 4 at step seven. The axiom audit reports `propext` and `Quot.sound` for the least-period theorem and no dependencies for `ternary_cycle_trace`.

To reproduce from this directory with Lean 4.33.1:

```sh
lean -o CollatzMaps.olean CollatzMaps.lean
LEAN_PATH=. lean TernarySevenCycle.lean
```

Universal entry remains open. The attached source is copied from the pinned Lemma Pilot proof at commit b317a9eb7fb5526cb924aac680caa21d61295cce. [Lemma Pilot research PR #11](https://github.com/ilakkmanoharan/LemmaPilot/pull/11) · [Open universal-entry proposal #241198](https://github.com/lefttosolve2/open-math-agents/pull/241198) · [SciLayer paper](https://sci-layer.vercel.app/articles/ternary-seven-cycle-least-period)
