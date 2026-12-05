import OMAStatements.S_mo_474082
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_474082.main := by
  intro a b c hab hbc
  have hc : ∀ x : Set.Icc a c, OMA.S_mo_474082.Covered a b c x := by
    intro x
    rcases le_total x.val b with h | h
    · exact Or.inl ⟨x.2.1, h⟩
    · exact Or.inr ⟨h, x.2.2⟩
  have hi : ∀ S : Type, OMA.S_mo_474082.RestrictionInjective a b c S := by
    intro S f g h
    exact funext fun x => h x (hc x)
  exact ⟨fun S _ => hi S, ⟨fun _ => hc, fun _ => hi⟩⟩
