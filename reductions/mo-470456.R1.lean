import OMAStatements.S_mo_470456

-- Reduction mo-470456.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_470456_R1

open OMA.S_mo_470456

def H1 : Prop := ∀ (V : Type) [Fintype V] (G H : SimpleGraph V), ((∃ x, rawAdjacent G H x x) ↔ ∃ a b, (G ⊔ H).Adj a b)

def H2 : Prop := ∀ (V : Type) [Fintype V] (G H : SimpleGraph V), ((∃ (k : ℕ) (f : V × V → Fin k),
        ∀ x y, rawAdjacent G H x y → f x ≠ f y) ↔ ¬ ∃ a b, (G ⊔ H).Adj a b)

def H3 : Prop := ∀ (V : Type) [Fintype V] (G H : SimpleGraph V), (G ⊔ H).chromaticNumber ≤ (crossed G H).chromaticNumber

def H4 : Prop := ∀ (V : Type) [Fintype V] (G H : SimpleGraph V), (∀ (k : ℕ) (c : V → Fin k),
        (∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) →
        (crossed G H).chromaticNumber ≤ colorBound k c) ∧ ∀ (k : ℕ) (c : V → Fin k), Function.Surjective c →
        (∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) →
        (crossed G H).chromaticNumber = colorBound k c

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_470456.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_470456_R1
