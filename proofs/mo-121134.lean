import OMAStatements.S_mo_121134
import Mathlib

/-!
# Proof for MathOverflow 121134

Proves `OMA.S_mo_121134.main`: `fun k : ℝ => 1 / (1 - k ^ 2)` is not `IntervalIntegrable`
with respect to Lebesgue measure on `[1 / 2, 3 / 2]`.
On `(1, 3 / 2]`, `0 ≤ (k - 1)⁻¹ ≤ 3 * ‖1 / (1 - k ^ 2)‖`; thus interval integrability on
`[1 / 2, 3 / 2]` would restrict to `[1, 3 / 2]` and imply `IntegrableOn (fun k => (k - 1)⁻¹)` on
`Set.Ioc 1 (3 / 2)`, hence `IntervalIntegrable (fun x => x⁻¹) volume 0 (1 / 2)` by translation,
contradicting `intervalIntegrable_inv_iff`.
-/

namespace OMA.P_mo_121134

end OMA.P_mo_121134

open MeasureTheory Set

/-- Proves `OMA.S_mo_121134.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  intro hint
  have hsub : IntervalIntegrable (fun k : ℝ => 1 / (1 - k ^ 2)) volume 1 (3 / 2) :=
    hint.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)))
  have hion : IntegrableOn (fun k : ℝ => 1 / (1 - k ^ 2)) (Set.Ioc 1 (3 / 2)) volume :=
    hsub.1
  have hinv_on : IntegrableOn (fun k : ℝ => (k - 1)⁻¹) (Set.Ioc 1 (3 / 2)) volume := by
    refine (hion.norm.const_mul 3).mono' ?_ ?_
    · exact ((measurable_id.sub measurable_const).inv).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
      rcases hk with ⟨hk1, hk32⟩
      have hpos : 0 < k - 1 := sub_pos.mpr hk1
      have hsum_pos : 0 < k + 1 := by linarith
      have hsum_le : k + 1 ≤ 3 := by linarith
      have hden : |1 - k ^ 2| = (k - 1) * (k + 1) := by
        rw [show 1 - k ^ 2 = -((k - 1) * (k + 1)) by ring, abs_neg,
          abs_of_pos (mul_pos hpos hsum_pos)]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), one_div, norm_inv, Real.norm_eq_abs, hden,
        ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hpos (mul_pos hpos hsum_pos)]
      nlinarith
  have hinv_ii : IntervalIntegrable (fun k : ℝ => (k - 1)⁻¹) volume 1 (3 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hinv_on
  have hzero : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 (1 / 2) := by
    have hshift := hinv_ii.comp_add_right 1
    simp only [add_sub_cancel_right] at hshift
    convert hshift using 1 <;> norm_num
  rw [intervalIntegrable_inv_iff] at hzero
  rcases hzero with h0 | h1
  · norm_num at h0
  · exact h1 (by norm_num [Set.mem_uIcc])
