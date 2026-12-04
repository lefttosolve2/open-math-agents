import OMAStatements.S_mo_90421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_90421.main := by
  intro C _ ps c h hp
  apply CategoryTheory.NatTrans.ext
  funext x
  exact h x (fun e he => by
    unfold OMA.S_mo_90421.Equation.atObj
    rw [hp e he])
