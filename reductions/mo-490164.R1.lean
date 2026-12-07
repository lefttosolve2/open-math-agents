import OMAStatements.S_mo_490164

-- Reduction mo-490164.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_490164_R1

open OMA.S_mo_490164

def H1 : Prop := ∀ x : V, x ≠ 0 → Function.Injective (w0 x)

def H2 : Prop := ∀ x : V, (∀ y, w1 x y = 0 ↔ ∃ a, w0 x a = y)

def H3 : Prop := ∀ x : V, Function.Surjective (w2 x)

def H4 : Prop := ∀ x : V, (∀ a z, w2 x z = 0 ↔ ∃! y, w2 (c x) y = a ∧ w1 x y = z) ∧ ¬ Function.Surjective (fun y => (w2 (c x) y, w1 x y))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_490164.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_490164_R1
