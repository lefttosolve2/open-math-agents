import OMAStatements.S_mo_94143
import Mathlib

namespace OMA.P94143

lemma tri (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h]; omega

lemma prod_eq (k : ℕ) :
    ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, tri, pow_add]
    simp [pow_succ, pow_add]

end OMA.P94143

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  refine ⟨OMA.P94143.prod_eq, ?_⟩
  have hg : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => by rw [OMA.P94143.prod_eq]; positivity) (fun k => ?_) hg
  rw [OMA.P94143.prod_eq]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have : k ≤ k * (k + 1) / 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · apply (Nat.le_div_iff_mul_le (by norm_num)).2
      nlinarith
  exact this
