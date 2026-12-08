import Mathlib

/-!
# Orthogonal matrices with non-vanishing upper triangle and a controlled lower-right block
Source: https://mathoverflow.net/questions/225395

The asker wants, for fixed `alpha, epsilon` and all large even `m`, an orthogonal `m x m` matrix `T`
with (1) `T i j ≠ 0` for `i ≤ j`; (2) `epsilon ≤ min_{i > [alpha m]} sum_{j > [alpha m]} T i j ^ 2 ≤ 1 - epsilon`;
(3) no choice of equally many rows from the top `[alpha m]` rows and from the bottom rows of the
last-columns block `R` gives equal submatrices `G = H` or `G = -H`.

Here indices are 0-based, `a = ⌊alpha * m⌋₊`, so "rows `[alpha m]+1..m`" are the `i` with `a ≤ i`.
The two-sided bound on the minimum is stated as: every row weight is `≥ epsilon`, and some row weight
is `≤ 1 - epsilon` (this is exactly `epsilon ≤ min ≤ 1 - epsilon`). Condition (3) is stated in the
strongest form: no top row of `R` equals, or is the negative of, any bottom row of `R`
(so no `G` and `H` of any size `≥ 1` can satisfy `G = ± H`).
We take `epsilon < 1/2`: for `epsilon > 1/2` condition (2) is contradictory.
-/

namespace OMA.S_mo_225395

theorem main : ∀ α ε : ℝ, 0 < α → α < 1 → 0 < ε → ε < 1 / 2 →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Even m →
      ∃ T : Matrix (Fin m) (Fin m) ℝ,
        T.transpose * T = 1 ∧
        (∀ i j : Fin m, i ≤ j → T i j ≠ 0) ∧
        (∀ i : Fin m, ⌊α * (m : ℝ)⌋₊ ≤ i.val →
          ε ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => ⌊α * (m : ℝ)⌋₊ ≤ j.val), T i j ^ 2) ∧
        (∃ i : Fin m, ⌊α * (m : ℝ)⌋₊ ≤ i.val ∧
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => ⌊α * (m : ℝ)⌋₊ ≤ j.val), T i j ^ 2 ≤ 1 - ε) ∧
        (∀ i i' : Fin m, i.val < ⌊α * (m : ℝ)⌋₊ → ⌊α * (m : ℝ)⌋₊ ≤ i'.val →
          (∃ j : Fin m, ⌊α * (m : ℝ)⌋₊ ≤ j.val ∧ T i j ≠ T i' j) ∧
          (∃ j : Fin m, ⌊α * (m : ℝ)⌋₊ ≤ j.val ∧ T i j ≠ -T i' j)) := by
  sorry

end OMA.S_mo_225395
