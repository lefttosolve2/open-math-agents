import Mathlib

/-!
# Is there a Hausdorff space whose "covering problem" has intermediate complexity?

Source: https://mathoverflow.net/questions/376962
Credit: @nlhoahiep

Question, as the source states it: "For a 'reasonable' pointclass Γ, say that a
second-countable space (X, τ) is Γ-describable iff for some (equivalently, every)
enumerated subbase B = (B_i)_{i ∈ ω} we have
{⟨f, g⟩ ∈ (2^ω)² : ⋃_{f(i) = 1} B_i = ⋃_{g(j) = 1} B_j} ∈ Γ.
Is there a second-countable Hausdorff space which is properly Π⁰_α-describable
for some countable α > 2?"

Conventions (standard readings, none stated otherwise in the source):
* Cantor space `2^ω` is modeled as `ℕ → Bool` with the product of discrete topologies,
  and `(2^ω)²` is `(ℕ → Bool) × (ℕ → Bool)` with the product topology. For an enumerated
  family `B : ℕ → Set X`, the covering-equality set `CoveringEqSet B` consists of all
  pairs `(f, g)` such that `⋃ (i : ℕ) (_ : f i = true), B i = ⋃ (j : ℕ) (_ : g j = true), B j`.
* The boldface Borel pointclasses `Σ⁰_α` (`IsBoldfaceSigma0 α`) and `Π⁰_α`
  (`IsBoldfacePi0 α`, complements of `Σ⁰_α` sets) follow Kechris (*Classical Descriptive
  Set Theory*, §11.B): `Σ⁰_1` consists of open sets, and for `1 < α`, `Σ⁰_α` consists of
  countable unions of sets whose complements lie in `Σ⁰_β` for various `1 ≤ β < α`.
* A countable ordinal `α > 2` is an element `α : Ordinal.{0}` with `2 < α` and
  `α.card ≤ Cardinal.aleph0` (equivalently `α < ω₁`). Every countable ordinal lives in
  `Ordinal.{0}`.
* A second-countable Hausdorff space is a type `X : Type` equipped with
  `TopologicalSpace X`, `SecondCountableTopology X`, and `T2Space X`. Every
  second-countable Hausdorff space embeds as a set into `ℕ → Bool` via a countable basis
  (hence has cardinality at most `2^ℵ₀`), so quantifying over `X : Type` loses nothing.
* `IsGammaDescribable Γ X` requires that `CoveringEqSet B` belongs to `Γ` for *every*
  enumerated subbase `B : ℕ → Set X` (`TopologicalSpace.generateFrom (Set.range B) = tX`).
  Using `∃ B` over subbases would fail on the source's own examples (the standard
  subbases of Cantor space and Baire space yield `Δ⁰₂` and `Σ⁰₂` equality sets
  respectively, not properly `Π⁰₂` and `Π¹₁`), whereas `∀ B` over subbases is equivalent
  (for any pointclass closed under continuous preimages, including every `Σ⁰_α` and
  `Π⁰_α`) to `∀ B` over bases, to `∀ B` over all sequences of open sets, and to
  `∃ B` (equivalently `∀ B`) over bases in which every basic open set appears infinitely
  often.
* "Properly `Π⁰_α`-describable" follows the standard descriptive set theory meaning:
  `Π⁰_α`-describable and not `Σ⁰_α`-describable (equivalently, not `Δ⁰_α`-describable).

`main` states the positive answer.
-/

namespace OMA.S_mo_376962

/-- The boldface additive Borel pointclass `Σ⁰_α` on a topological space `Y`
(following Kechris, *Classical Descriptive Set Theory*, §11.B): `Σ⁰_1` consists of open sets,
and for `1 < α`, `Σ⁰_α` consists of countable unions of sets in `Π⁰_β` for various
`1 ≤ β < α`. -/
inductive IsBoldfaceSigma0 {Y : Type*} [TopologicalSpace Y] : Ordinal.{0} → Set Y → Prop
  | open_set {U : Set Y} : IsOpen U → IsBoldfaceSigma0 1 U
  | countable_union {α : Ordinal.{0}} {β : ℕ → Ordinal.{0}} {f : ℕ → Set Y} :
      1 < α →
      (∀ n, 1 ≤ β n) →
      (∀ n, β n < α) →
      (∀ n, IsBoldfaceSigma0 (β n) (f n)ᶜ) →
      IsBoldfaceSigma0 α (⋃ n, f n)

/-- The boldface multiplicative Borel pointclass `Π⁰_α` on a topological space `Y`,
consisting of complements of sets in `Σ⁰_α`. -/
def IsBoldfacePi0 {Y : Type*} [TopologicalSpace Y] (α : Ordinal.{0}) (A : Set Y) : Prop :=
  IsBoldfaceSigma0 α Aᶜ

/-- Given an enumerated family `B : ℕ → Set X`, the set of pairs `(f, g) ∈ (2^ω)²` whose
indexed unions over `B` coincide: `{⟨f, g⟩ : ⋃_{f(i) = 1} B_i = ⋃_{g(j) = 1} B_j}`. -/
def CoveringEqSet {X : Type*} (B : ℕ → Set X) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p | (⋃ (i : ℕ) (_ : p.1 i = true), B i) = ⋃ (j : ℕ) (_ : p.2 j = true), B j}

/-- A topological space `X` is `Γ`-describable if for every enumerated subbase `B` of `X`,
the covering-equality set `CoveringEqSet B` belongs to `Γ`. -/
def IsGammaDescribable (Γ : Set ((ℕ → Bool) × (ℕ → Bool)) → Prop)
    (X : Type*) [tX : TopologicalSpace X] : Prop :=
  ∀ B : ℕ → Set X, TopologicalSpace.generateFrom (Set.range B) = tX → Γ (CoveringEqSet B)

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      SecondCountableTopology X ∧ T2Space X ∧
      ∃ α : Ordinal.{0}, 2 < α ∧ α.card ≤ Cardinal.aleph0 ∧
        IsGammaDescribable (IsBoldfacePi0 α) X ∧
        ¬ IsGammaDescribable (IsBoldfaceSigma0 α) X := by
  sorry

end OMA.S_mo_376962
