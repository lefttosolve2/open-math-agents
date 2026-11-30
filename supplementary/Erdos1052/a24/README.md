# Replaying the exponent-one exclusion for 73 at a = 24

The archive contains the Lean sources for `Erdos1052.Fifth73.exclusion_at_24` and `Erdos1052.Fifth73.witness_keeps_branch`. It targets Lean 4.33.1 and the [formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) whose statement defines `Erdos1052.IsUnitaryPerfect`.

Extract the archive. From that revision of the formal-conjectures checkout, with Elan and Python 3 available, run

```sh
lake exe cache get
lake build FormalConjectures.ErdosProblems.1052
lake env python3 /absolute/path/to/A24-proof/replay-a24.py
```

The replay compiles the modules in dependency order to a fresh temporary directory. It ends by printing the axioms of both theorems. Each list should contain only `propext`, `Classical.choice` and `Quot.sound`.

`A24.lean` gives the statement. `A24Reduction.lean` proves branch preservation for an arbitrary number satisfying its hypotheses. `A24UniformReduction.lean` proves preservation for the common search with five distinct witnesses. `A24TraceRoot.lean` assembles the sixteen checked parts of its numerical certificate. `A24Exclusion.lean` combines the two results.
