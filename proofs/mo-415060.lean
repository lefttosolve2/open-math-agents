import OMAStatements.S_mo_415060
import Mathlib

open OMA.S_mo_415060

theorem OMA.solution : type_of% @OMA.S_mo_415060.main := by
  refine ⟨fun inner A B C ha hb _ hab hac => by_contra fun h => ha ((hab.antisymm fun n hn => by_contra fun hna => h ⟨n, hn, hac hna⟩) ▸ hb), fun inner A matrix hne hA sg ag n => ?_⟩
  have amb (b : Set ℕ → Prop) : side matrix Set.univ b ↔ b A := by
    refine ⟨fun h => ?_, fun hb x _ => ?_⟩
    · obtain ⟨y, -, hy⟩ := h A trivial
      obtain ⟨z, hz⟩ := (sg A).2 rfl y
      exact (hy z trivial).resolve_left (not_not.2 hz)
    by_cases e : x = A
    · exact ⟨x, trivial, fun _ _ => .inr (e ▸ hb)⟩
    obtain ⟨y, hy⟩ := not_forall.1 (mt (sg x).1 e)
    exact ⟨y, trivial, fun z _ => .inl fun h => hy ⟨z, h⟩⟩
  have int (b : Set ℕ → Prop) : side matrix inner b := fun x hx => by
    have : ¬ ∀ y ∈ inner, ∃ z ∈ inner, matrix x y z := fun h => hA ((sg x).1 ((ag x hx).2 h) ▸ hx)
    push Not at this
    obtain ⟨y, hy, h⟩ := this
    exact ⟨y, hy, fun z hz => .inl (h z hz)⟩
  exact ⟨amb _, amb _, int _, int _⟩
