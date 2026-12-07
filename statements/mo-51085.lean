import Mathlib

/-!
# Subfields of ℂ isomorphic to ℝ that have Baire property, without Choice

Source: https://mathoverflow.net/questions/51085

Define a set-theoretic tree `(T, r)` as a strict partial order in which the set of strict
predecessors of every element is well-ordered, a branch of `T` as a maximal chain in `T`, and a
chain of length `ω₁` as a strictly increasing `ω₁`-indexed sequence in `T`. Let `DC(ω₁)` be the
principle that every tree `T` has a branch or a chain of length `ω₁`.

Does `ZF + DC(ω₁)` prove that there is a unique subfield of `ℂ` which is both isomorphic to `ℝ`
and has the Baire property?
-/

namespace OMA.S_mo_51085

/-- The first uncountable ordinal `ω₁`. -/
noncomputable def omega1 : Ordinal.{0} :=
  (Cardinal.aleph 1).ord

/-- A relation `r` on `T` is a set-theoretic tree if `r` is a strict partial order and, for every
`t : T`, the set `{s : T // r s t}` of strict predecessors of `t` is well-ordered by `r`. -/
def IsSetTree {T : Type} (r : T → T → Prop) : Prop :=
  IsStrictOrder T r ∧
    ∀ t : T, IsWellOrder {s : T // r s t} (fun a b => r a.1 b.1)

/-- A subset `C : Set T` is a chain in `(T, r)` if any two distinct elements of `C` are
`r`-comparable. -/
def IsTreeChain {T : Type} (r : T → T → Prop) (C : Set T) : Prop :=
  C.Pairwise fun x y => r x y ∨ r y x

/-- A tree `(T, r)` has a branch (a maximal chain under set inclusion). -/
def HasBranch {T : Type} (r : T → T → Prop) : Prop :=
  ∃ B : Set T, IsTreeChain r B ∧ ∀ C : Set T, IsTreeChain r C → B ⊆ C → C = B

/-- A tree `(T, r)` has a chain of length `ω₁` (a strictly order-preserving map from the initial
segment `{α : Ordinal // α < ω₁}` into `(T, r)`). -/
def HasOmega1Chain {T : Type} (r : T → T → Prop) : Prop :=
  ∃ f : {α : Ordinal.{0} // α < omega1} → T,
    ∀ a b : {α : Ordinal.{0} // α < omega1}, a < b → r (f a) (f b)

/-- The principle `DC(ω₁)`: for every tree `T`, `T` has a branch or `T` has a chain of length
`ω₁`. -/
def DCOmega1 : Prop :=
  ∀ (T : Type) (r : T → T → Prop), IsSetTree r → HasBranch r ∨ HasOmega1Chain r

/-- A subset `S` of a topological space `X` has the Baire property if `S` differs from an open set
`U` by a meagre (first-category) set. -/
def HasBaireProperty {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ IsMeagre (symmDiff S U)

theorem main :
    DCOmega1 →
      ∃! F : Subfield ℂ, Nonempty (F ≃+* ℝ) ∧ HasBaireProperty (F : Set ℂ) := by
  sorry

end OMA.S_mo_51085
