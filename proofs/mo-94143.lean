import OMAStatements.S_mo_94143
import Mathlib

theorem P94143.prod (k : ℕ) :
    ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    simp only [pow_one, sub_sub_cancel]
    rw [← pow_add]
    congr 1
    have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  refine ⟨P94143.prod, ?_⟩
  simp_rw [P94143.prod]
  apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have : k ≤ k * (k + 1) / 2 ∨ k = 0 ∨ k = 1 := by
    rcases Nat.lt_or_ge k 2 with h | h
    · omega
    · left
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
  rcases this with h | rfl | rfl
  · exact h
  · simp
  · simp
