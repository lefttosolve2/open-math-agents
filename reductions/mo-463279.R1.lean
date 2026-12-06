import OMAStatements.S_mo_463279

-- Reduction mo-463279.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_463279_R1

open OMA.S_mo_463279

def H1 : Prop := (∀ X (A : Act), Nonempty (Map (Free X) A ≃ (X → A.X)))

def H2 : Prop := (∀ X Y : Type, Nonempty (((Free X).X → Y) ≃ (X → Bool → Y)))

def H3 : Prop := (¬ (∀ A : Act, Nonempty (Unique (Map A (Free Unit)))))

def H4 : Prop := (∀ Ω : Act, (∀ A : Act, Nonempty (Map A Ω ≃ Sub A)) → ¬ Nonempty (Ω.X ≃ Set Unit))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_463279.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_463279_R1
