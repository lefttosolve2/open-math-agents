import OMAStatements.S_mo_439858
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP hzero
  refine ⟨MvPolynomial.rename e P, ?_, ?_⟩
  · intro h
    apply hP
    apply MvPolynomial.rename_injective e e.injective
    rw [h, map_zero]
  · intro z
    rw [MvPolynomial.eval_rename]
    exact hzero z