import OMAStatements.S_mo_96177

-- Reduction mo-96177.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_96177_R1

open OMA.S_mo_96177

def H1 : Prop := ∀ (k : Type) [Field k], LocalLift.{0,0} k

def H2 : Prop := ∀ (k : Type) [Field k], (liftingProduct k).fst = 1

def H3 : Prop := ∀ (k : Type) [Field k], (liftingProduct k).snd = mon (-1) (-1)

def H4 : Prop := ∀ (k : Type) [Field k], ¬ IsCechBoundary (liftingProduct k).snd ∧ (∀ m : ℤ, IsCechBoundary (m • (liftingProduct k).snd) ↔ (m : k) = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_96177.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_96177_R1
