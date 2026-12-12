import Mathlib

/-!
# Narrow compactness of finitely additive signed measures

Source: https://mathoverflow.net/questions/140760
Credit: @czm111111

We answer the original question about finite-variation *charges*.
Use the bounded linear functional model of a charge on bounded
measurable functions E, with total variation norm the dual norm.
The inclusion i of the bounded continuous tests is isometric. All
we need about E in the general theorem is this inclusion, so it
applies to either the Borel or the full power set convention. The
concrete version below uses all bounded functions, checks finite
additivity on indicators, and tests tail variation by duality on
functions vanishing on a compact set.

Relative compactness for the induced topology is equivalent to
uniform boundedness of the restricted functionals. For sequential
extraction we prove a stronger conclusion under uniform tightness,
even if the tail estimate is tested just on continuous functions, with no separability assumption.
The distinction matters already for Dirac charges on the natural
numbers. Even a sequentially compact singleton need not be tight.
-/

namespace OMA.S_mo_140760

open Set Filter Topology
open scoped BoundedContinuousFunction

universe u v

variable {X : Type u} [TopologicalSpace X] {E : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def tests (i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E) (μ : StrongDual ℝ E) :
    WeakDual ℝ (X →ᵇ ℝ) :=
  StrongDual.toWeakDual (μ.comp i.toContinuousLinearMap)

def NarrowRC (i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E) (S : Set (StrongDual ℝ E)) : Prop :=
  let t := TopologicalSpace.induced (tests i) inferInstance
  @IsCompact _ t (@closure _ t S)

def BoundedTests (i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E) (S : Set (StrongDual ℝ E)) : Prop :=
  ∃ M : ℝ, ∀ μ ∈ S, ‖(tests i μ).toStrongDual‖ ≤ M

def TightTests (i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E) (S : Set (StrongDual ℝ E)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S,
    ∀ f : X →ᵇ ℝ, (∀ x ∈ K, f x = 0) → ‖μ (i f)‖ ≤ ε * ‖f‖

def Extract (i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E) (S : Set (StrongDual ℝ E)) : Prop :=
  ∀ a : ℕ → StrongDual ℝ E, (∀ n, a n ∈ S) →
    ∃ (μ : StrongDual ℝ E) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : X →ᵇ ℝ, Tendsto (fun n => a (φ n) (i f)) atTop (𝓝 (μ (i f)))

abbrev AllTests (Y : Type u) := WithDiscreteTopology Y →ᵇ ℝ

noncomputable def mass {Y : Type u} (μ : StrongDual ℝ (AllTests Y)) (A : Set Y) : ℝ :=
  μ (BoundedContinuousFunction.indicator
    {y : WithDiscreteTopology Y | y.ofTopology ∈ A} (isClopen_discrete _))

def TightTV (S : Set (StrongDual ℝ (AllTests X))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S,
    ∀ f : AllTests X, (∀ x ∈ K, f (WithTopology.toTopology ⊥ x) = 0) → ‖μ f‖ ≤ ε * ‖f‖

theorem main :
    (∀ (X : Type u) [TopologicalSpace X] (E : Type v)
      [NormedAddCommGroup E] [NormedSpace ℝ E] (i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E)
      (S : Set (StrongDual ℝ E)), NarrowRC i S ↔ BoundedTests i S) ∧
    (∀ (X : Type u) [MetricSpace X] (E : Type v)
      [NormedAddCommGroup E] [NormedSpace ℝ E] (i : (X →ᵇ ℝ) →ₗᵢ[ℝ] E)
      (S : Set (StrongDual ℝ E)), BoundedTests i S → TightTests i S → Extract i S) ∧
    (∀ (X : Type u) [MetricSpace X],
      (∀ μ : StrongDual ℝ (AllTests X), mass μ ∅ = 0 ∧
        ∀ A B : Set X, Disjoint A B → mass μ (A ∪ B) = mass μ A + mass μ B) ∧
      ∃ i : (X →ᵇ ℝ) →ₗᵢ[ℝ] AllTests X,
        (∀ f x, i f (WithTopology.toTopology ⊥ x) = f x) ∧
        ∀ S : Set (StrongDual ℝ (AllTests X)), (∃ M : ℝ, ∀ μ ∈ S, ‖μ‖ ≤ M) →
          NarrowRC i S ∧ (TightTV S → Extract i S)) ∧
    (let i : (ℕ →ᵇ ℝ) →ₗᵢ[ℝ] (ℕ →ᵇ ℝ) := LinearIsometry.id
     let S := Set.range (fun n : ℕ => (BoundedContinuousFunction.evalCLM ℝ n :
       StrongDual ℝ (ℕ →ᵇ ℝ)))
     NarrowRC i S ∧ ¬ Extract i S ∧
       ∃ μ : StrongDual ℝ (ℕ →ᵇ ℝ), μ 1 = 1 ∧ (∀ f, 0 ≤ f → 0 ≤ μ f) ∧
         Extract i {μ} ∧ ¬ TightTests i {μ}) := by
  sorry

end OMA.S_mo_140760
