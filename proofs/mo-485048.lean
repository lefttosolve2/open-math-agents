import OMAStatements.S_mo_485048
import Mathlib
open OMA.S_mo_485048 Ordinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485048.main) := by
  rintro ⟨k, r, ar, P, Q, H⟩
  have := (H ω @isPrincipal_add_omega0 fun _ _ => False).2 fun F => ?_
  · simp at this
  obtain ⟨ξ, h⟩ := (H ω @isPrincipal_add_omega0 fun a b => a.1 < b.1).1 ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp⟩ F
  exact ⟨ξ, by rwa [show Atom.val (P ω) (fun a b : Below ω => a.1 < b.1) F (fun _ => ξ) = Atom.val (P ω) (fun _ _ => False) F fun _ => ξ from funext fun a => by cases a <;> simp [Atom.val]] at h⟩
