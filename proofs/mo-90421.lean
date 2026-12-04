import OMAStatements.S_mo_90421
import Mathlib

/-!
Two natural transformations are equal as soon as all their components are equal. Each premise
holds, hence holds at every object, so the hypothesis gives the conclusion at every object.
-/

theorem OMA.solution : type_of% @OMA.S_mo_90421.main := by
  intro C _ premises conclusion h hp
  show conclusion.left = conclusion.right
  apply CategoryTheory.NatTrans.ext
  funext x
  refine h x (fun e he => ?_)
  have h1 : e.left = e.right := hp e he
  show e.left.app x = e.right.app x
  rw [h1]
