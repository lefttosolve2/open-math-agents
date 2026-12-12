# Lean verification

GitHub Codespaces, Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).

- Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`

Run the following from the pinned Formal Conjectures checkout, with the argument pointing to the Lean file in this research directory.

```sh
lake env lean -j 1 /path/to/Level32ThreeDivision.lean
```

The check exited with status 0 and printed the following.

```text
'Level32BSD.threeDivisionPolynomial_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The verified statement is `∀ x : ℚ, 3 * x ^ 4 - 6 * x ^ 2 - 1 ≠ 0`. The separate Sha formalization goal remains open in this draft.
