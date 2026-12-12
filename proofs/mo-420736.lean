import OMAStatements.S_mo_420736
import Mathlib

/-!
All items are explicit rational-function computations.  Signs follow from positivity of
`phi(u) = (2 + u) / (1 + u)` for `u = r * r`.  The equatorial tangential curvature is computed
by writing `q = (1 + r * r)⁻¹` and reducing with `(1 + r * r) * q = 1`.
-/

open OMA.S_mo_420736 in
theorem OMA.solution : type_of% @OMA.S_mo_420736.main := by
  have h4 : ∀ r : Rat, 0 < r → tangentialK r 1 0 =
      (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) := by
    intro r hr
    have h0 : (1 + r * r : Rat) ≠ 0 := by positivity
    have hq : (1 + r * r) * (1 + r * r)⁻¹ = 1 := mul_inv_cancel₀ h0
    have hA : metricA r = r := rfl
    have hB : metricB r 1 = r * (r * r * r * r + 3 * r * r + 1) * (1 + r * r)⁻¹ := by
      unfold metricB psiFn phiFn
      linear_combination (-r) * hq
    have hN : -(metricA r * metricB_tt r 1 0) - metricA r * metricA r * metricB_r r 1 =
        2 * r ^ 6 * (1 + r * r)⁻¹ ^ 2 := by
      unfold metricA metricB_tt metricB_r psiFn psiDeriv phiFn
      rw [add_comm (r * r) 1, ← div_div]
      linear_combination (-3 * r ^ 4 * (2 + r * r) * (1 + r * r)⁻¹) * hq
    have hd1 : r * r * r * (r * (r * r * r * r + 3 * r * r + 1) * (1 + r * r)⁻¹) ≠ 0 := by
      positivity
    have hd2 : (r * r + 1) * (r * r * r * r + 3 * r * r + 1) ≠ 0 := by positivity
    unfold tangentialK
    rw [hN, hB, hA, div_eq_div_iff hd1 hd2]
    linear_combination
      (2 * r ^ 6 * (1 + r * r)⁻¹ * (r * r * r * r + 3 * r * r + 1)) * hq
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro f f' f'' hf
    constructor
    · unfold warpedKRad
      constructor
      · intro h
        have h1 : 0 ≤ f'' / f := by linarith
        have h2 := mul_nonneg h1 hf.le
        rwa [div_mul_cancel₀ f'' hf.ne'] at h2
      · intro h
        have h1 := div_nonneg h hf.le
        linarith
    · intro h1
      unfold warpedKTan
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (mul_self_nonneg f)
  · intro r s
    have hpos : (0 : Rat) < 1 + r * r := by nlinarith [mul_self_nonneg r]
    have hφ : 0 ≤ phiFn (r * r) := by
      unfold phiFn
      exact div_nonneg (by nlinarith [mul_self_nonneg r]) hpos.le
    have h1 : 0 ≤ r * r * s * s := by
      have e : r * r * s * s = (r * s) * (r * s) := by ring
      rw [e]
      exact mul_self_nonneg _
    constructor
    · unfold metricB psiFn cartesianPerturb phiFn
      ring
    · unfold cartesianPerturb
      exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hφ)
        (mul_nonneg h1 (mul_nonneg hφ hφ))) (mul_nonneg h1 h1)
  · intro r s u v hr hs hden
    have hB : 0 < metricB r s := by
      unfold metricB psiFn phiFn
      positivity
    have hBrr : 0 ≤ metricB_rr r s := by
      unfold metricB_rr psiDeriv2
      positivity
    refine ⟨hB, hBrr, ?_⟩
    unfold radialK
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_self_nonneg v) hB.le) hBrr)) hden.le
  · intro r hr
    refine ⟨h4 r hr, ?_⟩
    rw [h4 r hr]
    positivity
  · rw [h4 1 one_pos]
    norm_num
