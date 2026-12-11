import OMAStatements.S_mo_420736
import Mathlib

-- Problem: mo-420736
-- Upstream: https://mathoverflow.net/questions/420736
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_420736 in
theorem OMA.solution : type_of% @OMA.S_mo_420736.main := by
  have phi_pos (r : Rat) : 0 < phiFn (r * r) := by
    have := mul_self_nonneg r
    unfold phiFn
    positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f f' f'' hf
    constructor
    · unfold warpedKRad
      rw [neg_nonpos]
      simp [div_nonneg_iff, hf.le, not_le_of_gt hf]
    · intro h
      have h' : 0 ≤ f' := by linarith
      unfold warpedKTan
      apply div_nonpos_of_nonpos_of_nonneg _ (mul_self_nonneg f)
      have hs := mul_le_mul h h (by norm_num : (0 : Rat) ≤ 1) h'
      linarith
  · intro r s
    constructor
    · unfold metricB psiFn cartesianPerturb
      ring
    · have hφ := phi_pos r
      have hρ : 0 ≤ r * r * s * s := by
        rw [show r * r * s * s = (r * s) ^ 2 by ring]
        positivity
      unfold cartesianPerturb
      positivity
  · intro r s u v hr hs hden
    have hB : 0 < metricB r s := by
      have hφ := phi_pos r
      unfold metricB psiFn
      positivity
    have hBrr : 0 ≤ metricB_rr r s := by
      unfold metricB_rr psiDeriv2
      positivity
    refine ⟨hB, hBrr, ?_⟩
    unfold radialK
    have hv := mul_self_nonneg v
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hden.le
  · intro r hr
    have hd : 0 < r * r + 1 := by positivity
    have he : 0 < r * r * r * r + 3 * r * r + 1 := by positivity
    suffices heq : tangentialK r 1 0 =
        (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) by
      exact ⟨heq, by rw [heq]; positivity⟩
    unfold tangentialK metricA metricB_tt metricB_r metricB psiFn psiDeriv phiFn
    field_simp [hr.ne', hd.ne', he.ne']
    ring
  · norm_num [tangentialK, metricA, metricB_tt, metricB_r, metricB, psiFn, psiDeriv, phiFn]
