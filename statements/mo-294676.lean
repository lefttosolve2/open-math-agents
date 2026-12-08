import Mathlib

/-!
# Direct limits of σ-centered forcing notions

Source: https://mathoverflow.net/questions/294676
Credit: @bufoproover

Finite-support iterations of σ-centered posets of length less than 𝔠⁺ are
σ-centered. Does the corresponding conclusion hold for the following direct
limits? Let δ < 𝔠⁺ be a limit ordinal of uncountable cofinality, and let
⟨Pα : α < δ⟩ be a sequence of σ-centered posets such that:

1. Pα is a complete subposet of Pβ whenever α < β < δ.
2. Pγ is the union of the Pα for α < γ whenever γ < δ is a limit ordinal.

Must Pδ, the union of all the Pα for α < δ, be σ-centered? Does this hold
when δ = ω₁? The iteration result does not directly settle the question:
the quotient of two σ-centered posets need not be forced to be σ-centered.
The statement below asserts the affirmative answer to both questions.

Here 𝔠⁺ is the initial ordinal of the successor cardinal of the continuum,
uncountable cofinality means cofinality strictly greater than ℵ₀, and limit
ordinals exclude zero and successors. The stages are subsets of a common
partial order, with the inherited order, and smaller conditions are stronger.
Two conditions are compatible in a poset if they have a common lower bound
in that poset. A complete subposet preserves incompatibility and sends every
antichain maximal under inclusion to a maximal antichain. A poset is
σ-centered if it is the union of a family indexed by ℕ whose members are
centered: each finite subset of a member, including the empty subset, has a
common lower bound in the poset, not necessarily in that member.
-/

namespace OMA.S_mo_294676

universe v

variable {X : Type*} [PartialOrder X]

def IsSigmaCentered (P : Set X) : Prop :=
  ∃ C : ℕ → Set X, (⋃ n, C n) = P ∧
    ∀ (n : ℕ) (F : Set X), F.Finite → F ⊆ C n → (P ∩ lowerBounds F).Nonempty

def CompatibleIn (P : Set X) (p q : X) : Prop :=
  ∃ r ∈ P, r ≤ p ∧ r ≤ q

def IsCompleteSubposet (P Q : Set X) : Prop :=
  ∃ h : P ⊆ Q,
    (∀ p q : P, ¬ CompatibleIn P p.val q.val → ¬ CompatibleIn Q p.val q.val) ∧
    (∀ A : Set P,
      IsMaxAntichain (fun p q : P => CompatibleIn P p.val q.val) A →
      IsMaxAntichain (fun p q : Q => CompatibleIn Q p.val q.val)
        (Set.inclusion h '' A))

def UnionIsSigmaCenteredAt (δ : Ordinal) : Prop :=
  ∀ P : Set.Iio δ → Set X,
    (∀ α, IsSigmaCentered (P α)) →
    (∀ α β, α < β → IsCompleteSubposet (P α) (P β)) →
    (∀ γ : Set.Iio δ, Order.IsSuccLimit γ.val →
      P γ = ⋃ (α : {α : Set.Iio δ // α < γ}), P α.val) →
    IsSigmaCentered (⋃ α, P α)

theorem main :
    (∀ δ : Ordinal.{v},
      δ < Cardinal.ord (Order.succ Cardinal.continuum) →
      Order.IsSuccLimit δ →
      Cardinal.aleph0 < Ordinal.cof δ →
      UnionIsSigmaCenteredAt (X := X) δ) ∧
    UnionIsSigmaCenteredAt (X := X) (Ordinal.omega.{v} 1) := by
  sorry

end OMA.S_mo_294676
