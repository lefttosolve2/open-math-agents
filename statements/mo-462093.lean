import Mathlib

/-!
# Absolute continuity of t ↦ ‖u(t)‖² in H and Gelfand triple: are they equivalent?

Source: https://mathoverflow.net/questions/462093
Credit: @bufoproover

Let V be a separable Banach space and H a separable Hilbert space forming a
Gelfand triple V ⊂ H ⊂ V′, with both inclusions continuous, linear, injective,
and of dense range. The scalar field is taken to be ℝ, in keeping with the
energy identity as written, without a real part. The space V′ is the
continuous dual with its operator norm. For the inclusion i : V → H, the
canonical inclusion j : H → V′ is given by j(h)(v) = ⟨h, i(v)⟩_H.

The forward result cited from Section 7.2 of Tomáš Roubíček’s Nonlinear
Partial Differential Equations starts with u ∈ Lᵖ(0,1; V) and
∂ₜu ∈ Lᑫ(0,1; V′), where p,q ∈ (1,∞) and 1/p + 1/q = 1. It gives absolute
continuity of the squared H-norm and the energy identity: for all
t₁,t₂ ∈ [0,1], the change in the squared H-norm is twice the oriented
integral from t₁ to t₂ of the dual pairing of ∂ₜu(t) with u(t).

The question asks for the converse. Given u : [0,1] → V, suppose that
t ↦ ‖i(u(t))‖² is absolutely continuous on the closed interval [0,1] and
that ∂ₜu belongs to Lᑫ(0,1; V′) for some finite real q > 1. Must u belong
to Lᵖ(0,1; V) for the conjugate exponent p, satisfying 1/p + 1/q = 1?
The author considers this implication plausible, so the statement is the
affirmative claim. The energy identity is not assumed in the converse.

The Lᵖ and Lᑫ spaces are Bochner spaces for Lebesgue measure on (0,1).
The derivative is distributional: the embedded curve j ∘ i ∘ u is locally
Bochner integrable on (0,1), and a representative g of the derivative
satisfies ∫ φ g = −∫ φ′ (j ∘ i ∘ u) on (0,1) for every smooth real test
function compactly supported there. The curve is extended by zero outside
[0,1] only to express these predicates on functions defined on ℝ.
-/

namespace OMA.S_mo_462093

open MeasureTheory

def HasWeakTimeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) : Prop :=
  LocallyIntegrableOn f (Set.Ioo (0 : ℝ) 1) volume ∧
  LocallyIntegrableOn g (Set.Ioo (0 : ℝ) 1) volume ∧
  ∀ φ : TestFunction ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ℝ ⊤,
    (∫ t in Set.Ioo (0 : ℝ) 1, φ t • g t) =
      -(∫ t in Set.Ioo (0 : ℝ) 1, deriv (φ : ℝ → ℝ) t • f t)

theorem main :
    ∀ (V : Type*) (H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      (i : V →L[ℝ] H),
      let j : H → StrongDual ℝ V :=
        fun h => ContinuousLinearMap.comp (InnerProductSpace.toDualMap ℝ H h) i
      Function.Injective i → DenseRange i →
      Function.Injective j → DenseRange j →
      ∀ u : Set.Icc (0 : ℝ) 1 → V,
        let U : ℝ → V := Function.extend Subtype.val u (fun _ => 0)
        let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
        AbsolutelyContinuousOnInterval (fun t => ‖i (U t)‖ ^ (2 : ℕ)) 0 1 →
        ∀ q : ℝ, 1 < q →
          (∃ g : ℝ → StrongDual ℝ V,
            MemLp g (ENNReal.ofReal q) μ ∧
              HasWeakTimeDeriv (fun t => j (i (U t))) g) →
          ∀ p : ℝ, Real.HolderConjugate p q →
            MemLp U (ENNReal.ofReal p) μ := by
  sorry

end OMA.S_mo_462093
