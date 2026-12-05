import OMAStatements.S_mo_295243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  have hdvd : (k : ℤ) ∣ A.det := by
    have h1 : A.mulVec (fun _ => (1 : ℤ)) = fun _ => (k : ℤ) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, mul_one]
      exact hrow i
    have h2 := congrArg (fun v => (A.adjugate.mulVec v) ⟨0, hn⟩) h1
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul] at h2
    have h3 : ((A.det • (1 : Matrix (Fin n) (Fin n) ℤ)).mulVec fun _ => (1 : ℤ)) ⟨0, hn⟩ = A.det := by
      simp [Matrix.smul_mulVec]
    rw [h3] at h2
    have h4 : (A.adjugate.mulVec fun _ => (k : ℤ)) ⟨0, hn⟩
        = (k : ℤ) * (A.adjugate.mulVec fun _ => (1 : ℤ)) ⟨0, hn⟩ := by
      simp only [Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h4] at h2
    exact ⟨_, h2⟩
  refine ⟨hdvd, fun hdet => ?_⟩
  have hpos : 0 < |A.det| := abs_pos.2 hdet
  exact Int.le_of_dvd hpos ((dvd_abs _ _).2 hdvd)
