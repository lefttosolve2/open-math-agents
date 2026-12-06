import OMAStatements.S_mo_76579

-- Reduction mo-76579.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_76579_R1

open OMA.S_mo_76579

def H1 : Prop := ∀ {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P →o Q), (∀ p q, q ≤ f p → ∃ r ≤ p, f r ≤ q) →
    (∀ U : Set Q, Regular U → Regular (f ⁻¹' U))

def H2 : Prop := ∀ {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P →o Q), (f ⁻¹' (Set.univ : Set Q) = Set.univ)

def H3 : Prop := ∀ {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P →o Q), (∀ U V : Set Q, f ⁻¹' (U ∩ V) = f ⁻¹' U ∩ f ⁻¹' V)

def H4 : Prop := ∀ {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P →o Q), (∀ S : Set (Set Q), (∀ U ∈ S, Regular U) →
      f ⁻¹' dn (⋃₀ S) = dn (⋃₀ ((fun U : Set Q => f ⁻¹' U) '' S)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_76579.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_76579_R1
