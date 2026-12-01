import OMAStatements.S_mo_172071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  refine ⟨by simp [OMA.S_mo_172071.P], by simp [OMA.S_mo_172071.P], ?_, by simp [OMA.S_mo_172071.Q], ?_, ?_⟩
  · unfold OMA.S_mo_172071.Q; monicity!
  · simp [OMA.S_mo_172071.Q]
  · have hdeg : OMA.S_mo_172071.P.degree = 2 := by
      unfold OMA.S_mo_172071.P; compute_degree!
    rw [Polynomial.discr_of_degree_eq_two hdeg]
    simp [OMA.S_mo_172071.P]
