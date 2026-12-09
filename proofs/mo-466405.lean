import OMAStatements.S_mo_466405
import Mathlib

/-!
The set whose supremum defines `ky L` is contained in `[0, n]`, so it is enough to see that `n`
belongs to it. For `d = n` every index `i < n` has `d - i ≥ 1`, so each weight
`min 1 (max 0 (d - i))` equals `1` and the sum is `∑ i, L i > 0`. The second claim is the case
`n = 1`.
-/

open OMA.S_mo_466405 in
theorem OMA.solution : type_of% @OMA.S_mo_466405.main := by
  have key : ∀ {n : ℕ} (L : Fin n → ℝ), 0 < ∑ i, L i → ky L = (n : ℝ) := by
    intro n L hL
    unfold OMA.S_mo_466405.ky
    refine IsGreatest.csSup_eq ⟨⟨⟨Nat.cast_nonneg n, le_rfl⟩, ?_⟩, fun d hd => hd.1.2⟩
    have hterm : ∀ i : Fin n, min 1 (max 0 ((n : ℝ) - (i.val : ℝ))) * L i = L i := by
      intro i
      have h1 : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      rw [max_eq_right (by linarith), min_eq_left (by linarith), one_mul]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    exact hL.le
  refine ⟨key, fun L hL => ?_⟩
  have h1 := key L (by rw [Fin.sum_univ_one]; exact hL)
  rw [h1]
  exact Nat.cast_one
