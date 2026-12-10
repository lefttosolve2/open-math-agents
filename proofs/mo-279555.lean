import OMAStatements.S_mo_279555
import Mathlib

open OMA.S_mo_279555

theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K _
  refine ⟨fun M => ?_, fun v => ?_, fun v => ?_, by simp [Matrix.det_fin_two]⟩
  · rw [Matrix.eta_fin_two M]
    simp [nilpotent, Matrix.mul_fin_two]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨(M 0 0, M 0 1), ⟨⟨rfl, rfl⟩, h3, h2.symm⟩, fun p hp => Prod.ext hp.1.1.symm hp.1.2.symm⟩
    · rintro ⟨p, ⟨⟨h1, _⟩, h3, h4⟩, -⟩
      exact ⟨⟨h3.symm, h1.trans h4.symm⟩, h3⟩
  · simp [nilpotent, funext_iff, Fin.forall_fin_two, dotProduct, Fin.sum_univ_two]
    constructor
    · intro h
      exact ⟨v 0, ⟨rfl, h⟩, fun a ha => ha.1.symm⟩
    · rintro ⟨a, ⟨-, h⟩, -⟩
      exact h
  · simp [nilpotent, funext_iff, Fin.forall_fin_two, Matrix.vecMul]
    constructor
    · intro h
      exact ⟨v 1, ⟨h, rfl⟩, fun a ha => ha.2.symm⟩
    · rintro ⟨a, ⟨h, -⟩, -⟩
      exact h
