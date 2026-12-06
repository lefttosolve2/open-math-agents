import OMAStatements.S_mo_375576

-- Reduction mo-375576.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_375576_R1

open OMA.S_mo_375576

def H1 : Prop := (∀ (A : Type) [CommRing A], (∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) → N A = ⊤)

def H2 : Prop := (∀ (A : Type) [CommRing A] [IsLocalRing A],
      (∃ a b c d : IsLocalRing.ResidueField A,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) → N A = ⊤)

def H3 : Prop := N (ZMod 3) = ⊥

def H4 : Prop := N (ZMod 2) = ⊥

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_375576.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_375576_R1
