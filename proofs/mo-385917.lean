import OMAStatements.S_mo_385917
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_385917.main := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [OMA.S_mo_385917.F, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_apply]
