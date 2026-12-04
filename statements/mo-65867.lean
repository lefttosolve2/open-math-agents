import Mathlib

/-!
# Are affine continuous functions on Bauer sub-simplices of the probability measures given by integration over continuous functions?

Source: https://mathoverflow.net/questions/65867
Credit: @bufoproover

Let X be a compact nonmetrizable Hausdorff space. Write P(X) for its Radon
probability measures with the weak-* topology induced by real continuous
functions. By the Riesz representation theorem, P(X) is realized as the set
of positive functionals in the weak-* dual of C(X, ℝ) that take the constant
one to one. Evaluation at a function in C(X, ℝ) is integration against the
corresponding measure.

Let S be a compact convex subset of P(X), with the induced topology, whose
set E of extreme points is compact. The Bauer condition is that the
barycenter map from P(E) to S is injective, hence a homeomorphism. For a
Radon probability measure η on the Borel sets of E, its barycenter r(η)
satisfies r(η)(A) = ∫ ν(A) dη(ν) for every Borel set A in X. In the
weak-* dual this is expressed by testing against each f in C(X, ℝ):
r(η)(f) = ∫ ν(f) dη(ν). Every continuous real function on E extends to a
continuous affine function on S.

Must every continuous affine F from S to ℝ extend to a continuous affine
function on all of P(X), and thus be given on S by integration against
some continuous real function on X? Here affine means preserving all
two-point convex combinations with nonnegative real coefficients summing
to one, and an extension must agree with F at every point of S. The source
also asks the equivalent question of extending F to a continuous linear
functional on the real span of S in the weak-* space of signed Radon
measures of bounded variation. The statement gives the negative answer.
-/

namespace OMA.S_mo_65867

open MeasureTheory

abbrev MeasureDual (X : Type*) [TopologicalSpace X] :=
  WeakDual ℝ (ContinuousMap X ℝ)

def probabilitySet (X : Type*) [TopologicalSpace X] : Set (MeasureDual X) :=
  {μ | μ (ContinuousMap.const X (1 : ℝ)) = 1 ∧
    ∀ f : ContinuousMap X ℝ, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f}

def IsBauerSimplex {X : Type*} [TopologicalSpace X]
    (S : Set (MeasureDual X)) : Prop :=
  IsCompact S ∧ Convex ℝ S ∧ IsCompact (Set.extremePoints ℝ S) ∧
    (let E := ↥(Set.extremePoints ℝ S)
     letI : MeasurableSpace E := borel E
     ∃ r : {η : ProbabilityMeasure E // (η : Measure E).InnerRegular} → S,
       Function.Injective r ∧
         ∀ η (f : ContinuousMap X ℝ),
           (r η).val f = integral (η.val : Measure E) (fun ν : E => ν.val f))

def AffineOn {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    (s : Set V) (F : s → ℝ) : Prop :=
  ∀ (x y : s) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∀ h : a • x.val + b • y.val ∈ s,
      F ⟨a • x.val + b • y.val, h⟩ = a * F x + b * F y

theorem main :
    ¬ (∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      ¬ TopologicalSpace.MetrizableSpace X →
      ∀ (S : Set (MeasureDual X)) (hS : S ⊆ probabilitySet X),
        IsBauerSimplex S →
        ∀ F : ContinuousMap S ℝ, AffineOn S F →
          ∃ G : ContinuousMap (probabilitySet X) ℝ,
            AffineOn (probabilitySet X) G ∧
              ∀ μ : S, G ⟨μ.val, hS μ.property⟩ = F μ) := by
  sorry

end OMA.S_mo_65867
