import OMAStatements.S_mse_428731
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_428731.main := by
  constructor
  · intro α β γ f g h
    exact Function.Injective.of_comp h
  · intro h
    have hg := h Unit Bool Unit (fun _ => true) (fun _ => ()) (fun a b _ => Subsingleton.elim a b)
    have h2 : false = true := hg rfl
    exact Bool.false_ne_true h2
