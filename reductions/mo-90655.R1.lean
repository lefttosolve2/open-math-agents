import OMAStatements.S_mo_90655

-- Reduction mo-90655.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_90655_R1

open OMA.S_mo_90655

def H1 : Prop := ∀ (k H : Type u) [Field k] [Group H] [Finite H] (S : Subgroup H), Nonempty (indFunctor.{u} k S.subtype ⊣ resFunctor.{u} (k := k) S.subtype)

def H2 : Prop := ∀ (k H : Type u) [Field k] [Group H] [Finite H] (S : Subgroup H), Nonempty (resFunctor.{u} (k := k) S.subtype ⊣ indFunctor.{u} k S.subtype)

def H3 : Prop := ∀ (k H : Type u) [Field k] [Group H] [Finite H] (S : Subgroup H), Nonempty (indFunctor.{u} k S.subtype ≅ coindFunctor.{u} k S.subtype)

def H4 : Prop := ∀ (k H : Type u) [Field k] [Group H] [Finite H] (S : Subgroup H), (∀ A : Rep.{u} k S, FiniteDimensional k A.V →
    FiniteDimensional k (ind S.subtype A).V ∧ FiniteDimensional k (coind S.subtype A).V)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_90655.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_90655_R1
