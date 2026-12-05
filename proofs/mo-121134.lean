import OMAStatements.S_mo_121134
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1) ?_ (by norm_num) ?_
  · refine Asymptotics.IsBigO.of_bound 3 ?_
    have h1 : ∀ᶠ x in 𝓝[≠] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 2 :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hx1
    have hx2 : x + 1 ≠ 0 := by linarith [hx.1]
    have key : (1 : ℝ) / (1 - x ^ 2) = -(x - 1)⁻¹ * (x + 1)⁻¹ := by
      rw [show (1 : ℝ) - x ^ 2 = -((x - 1) * (x + 1)) by ring, one_div, inv_neg, mul_inv, neg_mul]
    rw [key, norm_mul, norm_neg]
    simp only [Real.norm_eq_abs]
    rw [abs_inv (x + 1)]
    have h3 : |x + 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h4 : 0 < |x + 1| := abs_pos.2 hx2
    have h5 : 1 ≤ 3 * |x + 1|⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h4]; linarith
    nlinarith [abs_nonneg ((x - 1)⁻¹), mul_le_mul_of_nonneg_left h5 (abs_nonneg ((x - 1)⁻¹))]
  · rw [Set.uIcc_of_le (by norm_num)]
    constructor <;> norm_num
