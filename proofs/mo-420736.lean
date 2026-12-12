import OMAStatements.S_mo_420736
import Mathlib
open OMA.S_mo_420736 in
/-- All claims are rational-function identities and sign checks, done by clearing denominators. -/
theorem OMA.solution : type_of% @OMA.S_mo_420736.main := by
  have hphi : ∀ r : ℚ, 0 < phiFn (r * r) := by
    intro r; simp only [phiFn]
    have := mul_self_nonneg r
    apply div_pos <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f f' f'' hf
    constructor
    · simp only [warpedKRad, neg_nonpos]
      constructor
      · intro h
        rcases lt_or_ge f'' 0 with hc | hc
        · have := div_neg_of_neg_of_pos hc hf
          linarith
        · exact hc
      · intro h; exact div_nonneg h hf.le
    · intro h1
      simp only [warpedKTan]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith
  · intro r s
    constructor
    · simp only [metricB, cartesianPerturb, psiFn]; ring
    · have hP := hphi r
      have ht : 0 ≤ r * r * s * s := by have := mul_self_nonneg (r * s); nlinarith
      simp only [cartesianPerturb]
      generalize phiFn (r * r) = P at hP ⊢
      generalize r * r * s * s = t at ht ⊢
      positivity
  · intro r s u v hr hs hden
    have hp := hphi r
    have hB : 0 < metricB r s := by
      simp only [metricB, psiFn]; positivity
    have hBrr : 0 ≤ metricB_rr r s := by
      simp only [metricB_rr, psiDeriv2]; positivity
    refine ⟨hB, hBrr, ?_⟩
    simp only [radialK]
    apply div_nonpos_of_nonpos_of_nonneg _ hden.le
    rw [neg_nonpos]
    have : 0 ≤ v * v := mul_self_nonneg v
    positivity
  · have formula : ∀ r : ℚ, 0 < r → tangentialK r 1 0 =
        (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) := by
      intro r hr
      have h1 : r * r + 1 ≠ 0 := by positivity
      have h2 : r * r * r * r + 3 * r * r + 1 ≠ 0 := by positivity
      have h3 : 1 + r * r ≠ 0 := by positivity
      have hB : r * 1 + r * r * r * ((2 + r * r) / (1 + r * r)) * (1 * 1 * 1) ≠ 0 := by positivity
      simp only [tangentialK, metricA, metricB, metricB_r, metricB_tt, psiFn, psiDeriv, phiFn]
      rw [div_eq_div_iff (by
        have : r * r * r * (r * 1 + r * r * r * ((2 + r * r) / (1 + r * r)) * (1 * 1 * 1)) ≠ 0 := by positivity
        simpa [mul_assoc] using this) (by positivity)]
      field_simp
      ring
    refine ⟨fun r hr => ⟨formula r hr, by rw [formula r hr]; positivity⟩, ?_⟩
    rw [formula 1 one_pos]; norm_num
