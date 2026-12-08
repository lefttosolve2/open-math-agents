import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

open NumberField

theorem OMA.solution :
    OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro K _ _ _ h1
  have hK : Module.finrank ℚ K = 2 := by
    rw [← Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K, h1,
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K, one_mul]
  refine ⟨?_, ?_⟩
  · have h := NumberField.abs_discr_gt_two (K := K) (by omega)
    rw [← Int.natCast_natAbs] at h
    omega
  · have hb := (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp h1
    let f : ℚ ≃+* maximalRealSubfield K := RingEquiv.ofBijective (algebraMap ℚ _) hb
    rw [← NumberField.discr_eq_discr_of_ringEquiv ℚ f, Rat.numberField_discr]
    simp
