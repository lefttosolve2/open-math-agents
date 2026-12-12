import OMAStatements.S_mo_420736
import Mathlib

open OMA.S_mo_420736

namespace OMA.P_mo_420736

lemma phi_pos (r : Rat) : 0 < phiFn (r * r) := by
  unfold phiFn
  have hrs : 0 ≤ r * r := mul_self_nonneg r
  positivity

end OMA.P_mo_420736

open OMA.P_mo_420736

theorem OMA.solution : type_of% @OMA.S_mo_420736.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f fp fpp hf
    constructor
    · unfold warpedKRad
      rw [← neg_div, div_nonpos_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact (not_le_of_gt hf h).elim
        · linarith
      · intro h
        exact Or.inr ⟨by linarith, hf.le⟩
    · intro hfp
      unfold warpedKTan
      apply div_nonpos_of_nonpos_of_nonneg _ (mul_self_nonneg f)
      nlinarith [mul_nonneg (sub_nonneg.mpr hfp) (sub_nonneg.mpr hfp)]
  · intro r s
    constructor
    · unfold metricB psiFn cartesianPerturb
      ring
    · unfold cartesianPerturb
      have hphi := phi_pos r
      have hsq : 0 ≤ r * r * s * s := by
        simpa only [mul_assoc] using mul_nonneg (mul_self_nonneg r) (mul_self_nonneg s)
      positivity
  · intro r s u v hr hs hden
    have hphi := phi_pos r
    have hb : 0 < metricB r s := by
      unfold metricB psiFn
      positivity
    have hbrr : 0 ≤ metricB_rr r s := by
      unfold metricB_rr psiDeriv2
      positivity
    refine ⟨hb, hbrr, ?_⟩
    unfold radialK
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_self_nonneg v) hb.le) hbrr)) hden.le
  · intro r hr
    have heq : tangentialK r 1 0 =
        (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) := by
      have hphi := phi_pos r
      have hb : 0 < r + r * r * r * phiFn (r * r) := by positivity
      unfold tangentialK metricA metricB_tt metricB_r metricB psiFn psiDeriv
      simp only [mul_one, mul_zero, zero_sub, sub_zero, one_mul, add_zero]
      unfold phiFn at hb ⊢
      field_simp (disch := positivity) <;> ring
    exact ⟨heq, by rw [heq]; positivity⟩
  · norm_num [tangentialK, metricA, metricB_tt, metricB_r, metricB, psiFn, psiDeriv, phiFn]
