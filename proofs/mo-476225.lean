import OMAStatements.S_mo_476225
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_476225.main := by
  intro z hz
  have hs : Summable (fun n : ℕ => z ^ (2 ^ n)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖z‖ ^ n) (summable_geometric_of_lt_one (norm_nonneg _) hz) ?_
    intro n
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hz.le (Nat.lt_two_pow_self).le
  unfold OMA.S_mo_476225.f
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, pow_one, ← pow_mul, pow_succ]
  ring_nf
