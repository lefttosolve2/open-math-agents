import OMAStatements.S_mo_121134
open OMA.S_mo_121134
open MeasureTheory Set
namespace OMAAux_S_mo_121134
open MeasureTheory
theorem main_aux : ¬ IntervalIntegrable (fun k : ℝ => 1/(1-k^2)) volume (1/2) (3/2)  := by
  intro h
  have h2 : IntervalIntegrable (fun k : ℝ => 1 / (1 + k)) volume (1/2) (3/2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 3/2)] at hx
    have := hx.1
    show 1 + x ≠ 0
    linarith
  have h3 : IntervalIntegrable (fun k : ℝ => (k - 1)⁻¹) volume (1/2) (3/2) := by
    have := (h2.sub (h.const_mul 2))
    refine this.congr_ae ?_
    refine ae_restrict_of_ae ?_
    have ne : ∀ᵐ k : ℝ ∂volume, k ≠ 1 ∧ k ≠ -1 := by
      refine Filter.Eventually.and ?_ ?_
      · exact Measure.ae_ne volume 1
      · exact Measure.ae_ne volume (-1)
    filter_upwards [ne] with k hk
    have a : 1 - k ≠ 0 := sub_ne_zero.mpr hk.1.symm
    have b : 1 + k ≠ 0 := fun e => hk.2 (by linarith)
    have c : k - 1 ≠ 0 := sub_ne_zero.mpr hk.1
    have d : 1 - k ^ 2 ≠ 0 := by
      rw [show 1 - k ^ 2 = (1 - k) * (1 + k) by ring]
      exact mul_ne_zero a b
    show 1 / (1 + k) - 2 * (1 / (1 - k ^ 2)) = (k - 1)⁻¹
    field_simp
    ring
  rw [intervalIntegrable_sub_inv_iff] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  · apply h3
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 3/2)]
    exact ⟨by norm_num, by norm_num⟩
end OMAAux_S_mo_121134

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by exact @OMAAux_S_mo_121134.main_aux
