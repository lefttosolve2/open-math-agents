import OMAStatements.S_mo_332597
import Mathlib
open OMA.S_mo_332597
theorem OMA.solution : type_of% @OMA.S_mo_332597.main := by
  refine ⟨⟨fun X Y => ⟨fun g x => (g (.inl x), g (.inr x)), fun g => Sum.elim (fun x => (g x).1) fun x => (g x).2, fun g => funext fun x => by cases x <;> rfl, fun g => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun X Y f hf => hf.prodMap hf, fun ⟨R, e, hn⟩ => ?_⟩
  have := congrFun ((e Bool Bool).injective (funext fun b => (congrFun (hn Unit Bool Bool (fun _ => b) Prod.fst) ()).symm.trans (congrFun (hn Unit Bool Bool (fun _ => b) Prod.snd) ()))) (false, true)
  cases this
