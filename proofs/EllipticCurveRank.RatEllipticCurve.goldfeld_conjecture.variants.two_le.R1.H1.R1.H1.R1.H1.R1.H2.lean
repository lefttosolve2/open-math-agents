import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open EllipticCurveRank

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro P _ H
  have hfin : {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ P d}.Finite :=
    (Set.finite_Icc (-(H:ℤ)) H).subset (fun d h => abs_le.mp h.1.2)
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
  apply Set.ncard_le_ncard _ hfin
  rintro _ ⟨a, ha, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
  obtain ⟨⟨h1, h2⟩, hsq, -, hP⟩ := ha
  have ha0 : a ≠ 0 := by omega
  refine ⟨⟨?_, ?_⟩, Int.squarefree_natCast.mpr hsq, hP⟩
  · exact_mod_cast ha0
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h2
