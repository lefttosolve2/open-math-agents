import OMAStatements.S_mo_42015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42015.main := by
  rintro q hq ⟨I, h1, h2⟩
  have hfun : (fun u : OMA.S_mo_42015.U =>
      u.val.det * ((u⁻¹ * (1 : OMA.S_mo_42015.U)).val.det)) = (fun _ => (1 : ℂ) * 1) := by
    funext u
    simp only [mul_one]
    rw [← Matrix.det_mul]
    simp
  rw [hfun, h1] at h2
  have hdet : (OMA.S_mo_42015.rho q).det = q := by
    simp [OMA.S_mo_42015.rho, Matrix.det_diagonal, Fin.prod_univ_two]
  have hone : ((1 : OMA.S_mo_42015.U).val).det = 1 := by simp
  rw [hdet, hone] at h2
  apply hq
  by_cases hq0 : q = 0
  · subst hq0
    simp at h2
  · field_simp at h2
    exact h2
