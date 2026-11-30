import OMAStatements.S_mo_391652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391652.main := by
  intro X _ _ _ K f hf
  exact ⟨ContractingWith.fixedPoint f hf, hf.fixedPoint_isFixedPt, fun y hy => hf.fixedPoint_unique hy⟩
