import OMAStatements.S_mo_317424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317424.main := by
  intro X _ _ _ K f hf
  refine ⟨ContractingWith.fixedPoint f hf, hf.fixedPoint_isFixedPt, fun y hy => ?_⟩
  exact hf.fixedPoint_unique hy
