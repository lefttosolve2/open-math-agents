import OMAStatements.S_mo_295243
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  have hdvd : (k : ℤ) ∣ A.det := by
    have h1 : (A.adjugate * A) *ᵥ (fun _ => (1 : ℤ)) = A.adjugate *ᵥ (A *ᵥ (fun _ => (1 : ℤ))) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    have h2 : A *ᵥ (fun _ => (1 : ℤ)) = fun _ => (k : ℤ) := by
      funext i
      simp [Matrix.mulVec, dotProduct, hrow i]
    rw [h2, Matrix.adjugate_mul] at h1
    have h3 := congrFun h1 ⟨0, hn⟩
    simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply] at h3
    refine ⟨∑ j, A.adjugate ⟨0, hn⟩ j, ?_⟩
    rw [h3, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  refine ⟨hdvd, fun hne => ?_⟩
  have hpos : 0 < |A.det| := abs_pos.mpr hne
  exact Int.le_of_dvd hpos ((dvd_abs _ _).mpr hdvd)
