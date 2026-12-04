import OMAStatements.S_mo_439858
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP h
  refine ⟨MvPolynomial.rename e P, ?_, fun z => ?_⟩
  · intro h0
    apply hP
    apply MvPolynomial.rename_injective e e.injective
    rw [h0, map_zero]
  · rw [MvPolynomial.eval_rename]
    exact h z
