import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compact embedding of the Sobolev space Hᵐ(Ω) and L²(Ω) from Rellich–Kondrachov theorem

Source: https://mathoverflow.net/questions/381008

For open subsets of the real line, use the one-dimensional characterization of weak
derivatives by locally absolutely continuous representatives. The increment identity
on every closed subinterval of the open set expresses that characterization, including
on disconnected domains. The unit ball uses the equivalent Sobolev norm given by the
maximum of the L² norms of the derivatives of orders zero through m.

The map between domains is extension by zero. The target of the compactness
comparison is any superset with restricted Lebesgue measure. For the subsequent
map into the negative-order Sobolev space, the target is Lebesgue measurable.
Relative compactness is expressed by total boundedness in the complete L² target.
The equivalence transfers the Rellich–Kondrachov compactness given in the question
to either target. The result also proves compactness for bounded intervals
(including those in the author's follow-up), and supplies a bounded open domain
where compactness fails. For a closed interval in the follow-up, use its
interior for the Sobolev space. The endpoints have zero Lebesgue measure.

On the real line, realize Hᵐ by closing the jets of smooth compactly supported
functions in the finite product of L² spaces. Use its continuous dual for the
negative-order Sobolev space. The second embedding in the Aubin–Lions chain is
integration against the zeroth derivative after zero extension.
-/

namespace OMA.S_mo_381008

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

/-- Square-integrable functions on a domain, using Lebesgue measure restricted to it. -/
abbrev DomainL2 (Ω : Set ℝ) := Lp ℂ 2 (volume.restrict Ω)

/-- The increment characterization of the weak derivative on a real open set. -/
def WeakDerivative (Ω : Set ℝ) (u v : DomainL2 Ω) : Prop :=
  ∃ f : ℝ → ℂ, f =ᵐ[volume.restrict Ω] (u : ℝ → ℂ) ∧
    ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Ω →
      f b - f a = ∫ x in a..b, v x

/-- The L² image of the unit ball for the maximum norm on the Sobolev space. -/
def sobolevBall (m : ℕ) (Ω : Set ℝ) : Set (DomainL2 Ω) :=
  {u | ∃ w : Fin (m + 1) → DomainL2 Ω, w 0 = u ∧
    (∀ k, ‖w k‖ ≤ 1) ∧ (∀ k : Fin m, WeakDerivative Ω (w k.castSucc) (w k.succ))}

/-- Extend an L² class on Ω by zero into a larger measure space. -/
def zeroExtend {Ω : Set ℝ} {μ : Measure ℝ} (hΩ : MeasurableSet Ω)
    (hμ : μ.restrict Ω = volume.restrict Ω) (u : DomainL2 Ω) : Lp ℂ 2 μ :=
  ((memLp_indicator_iff_restrict hΩ).2
    (hμ.symm ▸ Lp.memLp u)).toLp (Ω.indicator (u : ℝ → ℂ))

/-- Compactness of the canonical Sobolev embedding followed by zero extension. -/
def CompactInto (m : ℕ) (Ω : Set ℝ) {μ : Measure ℝ} (hΩ : MeasurableSet Ω)
    (hμ : μ.restrict Ω = volume.restrict Ω) : Prop :=
  TotallyBounded (zeroExtend hΩ hμ '' sobolevBall m Ω)

/-- Square-integrable functions on the full real line. -/
abbrev WholeL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The closed graph of the derivatives through order m on the real line,
constructed by completing the span of the jets of smooth compactly supported real tests. -/
def wholeSobolev (m : ℕ) : Submodule ℂ (Fin (m + 1) → WholeL2) :=
  (Submodule.span ℂ {w | ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ k : Fin (m + 1), (w k : ℝ → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (iteratedDeriv (k : ℕ) f x)}
  ).topologicalClosure

theorem main :
    (∀ (m : ℕ) (_ : 1 ≤ m) (Ω U : Set ℝ) (hΩ : IsOpen Ω)
      (h : Ω ⊆ U),
      (CompactInto m Ω hΩ.measurableSet (Measure.restrict_restrict_of_subset h) ↔
        TotallyBounded (sobolevBall m Ω)) ∧
      (CompactInto m Ω hΩ.measurableSet rfl ↔ TotallyBounded (sobolevBall m Ω))) ∧
    (∀ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ), a < b →
      TotallyBounded (sobolevBall m (Ioo a b))) ∧
    (∀ (m : ℕ) (_ : 1 ≤ m), ∃ (Ω : Set ℝ) (hΩ : IsOpen Ω),
      Ω.Nonempty ∧ Ω ⊂ Ioo (0 : ℝ) 1 ∧
      ¬ CompactInto m Ω hΩ.measurableSet rfl ∧
      ∀ h : Ω ⊆ Ioo (0 : ℝ) 1,
        ¬ CompactInto m Ω hΩ.measurableSet (Measure.restrict_restrict_of_subset h)) ∧
    (∀ (m : ℕ) (U : Set ℝ) (hU : MeasurableSet U),
      ∃ j : DomainL2 U →L[ℂ] StrongDual ℂ (wholeSobolev m),
        Function.Injective j ∧
        (∀ (f : DomainL2 U) (w : wholeSobolev m), ‖j f w‖ ≤ ‖f‖ * ‖w‖) ∧
        ∀ (f : DomainL2 U) (w : wholeSobolev m),
          j f w = ∫ x, zeroExtend hU rfl f x * (w.val 0) x) := by sorry

end

end OMA.S_mo_381008
