import OMAStatements.S_mo_476225
import Mathlib

/-!
For `‖z‖ < 1` the series `∑ z ^ (2 ^ n)` converges absolutely (its terms are bounded by
`‖z‖ ^ n`). Splitting off the first term `z` and writing `z ^ (2 ^ (n + 1)) = (z ^ 2) ^ (2 ^ n)`
gives `f z = z + f (z ^ 2)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476225.main := by
  intro z hz
  have hs : Summable (fun n : ℕ => z ^ (2 ^ n)) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
    intro n
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg z) hz.le n.lt_two_pow_self.le
  have key : OMA.S_mo_476225.f z = z + OMA.S_mo_476225.f (z ^ 2) := by
    unfold OMA.S_mo_476225.f
    rw [hs.tsum_eq_zero_add]
    congr 1
    · simp
    · refine tsum_congr ?_
      intro n
      rw [← pow_mul, pow_succ, mul_comm]
  rw [key]
  ring
