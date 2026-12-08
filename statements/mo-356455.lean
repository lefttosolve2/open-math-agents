import Mathlib

/-!
# Markov semigroups and resolvents, difference of continuity

Source: https://mathoverflow.net/questions/356455
Credit: @bufoproover

Let (E, d) be a locally compact separable metric space with its Borel
σ-algebra. Represent the Markov process by its measurable probability
transition kernels K_t for nonnegative real times t. The kernel K_0 is
the identity, and the Chapman–Kolmogorov law holds at every starting
point for all nonnegative times.

For each bounded Borel measurable f : E → ℝ and t > 0, let P_t f(x) be
the expectation of f(X_t) under the law started at x, given by integration
against K_t(x, ·). For α > 0 let R_α f(x) be the Lebesgue integral of
exp(-α t) P_t f(x) over positive real times. The time integrand is
required to be integrable for every such α, f, and x. Including time
zero would not change the integral.

Suppose there is a common exponent λ > 0 such that for every α > 0
there is a constant C > 0, independent of f, x, and y, with
|R_α f(x) - R_α f(y)| ≤ C ‖f‖∞ d(x, y)^λ for every bounded Borel
measurable f and all x, y ∈ E. Here ‖f‖∞ is the pointwise supremum
of |f|, not an essential supremum.

Assume the process is symmetric with respect to a σ-finite Borel
measure m: for every t > 0 and Borel sets A and B, the integral of
K_t(x, B) over A against m equals the integral of K_t(x, A) over B
against m. No full-support condition is imposed on m.

Must P_t f be Hölder continuous in x for every t > 0 and every bounded
Borel measurable f? The affirmative statement asks for a positive
exponent and constant that may depend on t and f, with the Hölder
bound holding for all x, y ∈ E, not merely for an almost-everywhere
version. The source notes that under the additional ultracontractivity
condition P_t(L¹(E, m)) ⊆ L∞(E, m) for t > 0, one can write
P_t f = R_1 h for f ∈ L²(E, m) with h bounded and measurable.
Ultracontractivity is not assumed in the question.
-/

namespace OMA.S_mo_356455

open MeasureTheory ProbabilityTheory

def BoundedMeasurable {E : Type*} [MeasurableSpace E] (f : E → ℝ) : Prop :=
  Measurable f ∧ BddAbove (Set.range fun x => ‖f x‖₊)

noncomputable def semigroupApply {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) (t : NNReal) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y ∂(K t x)

noncomputable def laplaceIntegrand {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) (α : ℝ) (f : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  Real.exp (-α * t) * semigroupApply K (Real.toNNReal t) f x

noncomputable def resolvent {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) (α : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), laplaceIntegrand K α f x t ∂volume

theorem main :
    ∀ {E : Type*} [MetricSpace E] [LocallyCompactSpace E]
      [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
      (m : Measure E) [SigmaFinite m] (K : NNReal → Kernel E E),
      (∀ t, IsMarkovKernel (K t)) →
      K 0 = (1 : Kernel E E) →
      (∀ s t, K (s + t) = Kernel.comp (K t) (K s)) →
      (∀ (α : ℝ), 0 < α → ∀ (f : E → ℝ), BoundedMeasurable f → ∀ x : E,
        IntegrableOn (laplaceIntegrand K α f x) (Set.Ioi (0 : ℝ)) volume) →
      (∀ t : NNReal, 0 < t → (K t).IsReversible m) →
      (∃ r : NNReal, 0 < r ∧
        ∀ α : ℝ, 0 < α → ∃ C : NNReal, 0 < C ∧
          ∀ f : E → ℝ, BoundedMeasurable f →
            HolderWith (C * (⨆ x : E, ‖f x‖₊)) r (resolvent K α f)) →
      ∀ t : NNReal, 0 < t → ∀ f : E → ℝ, BoundedMeasurable f →
        ∃ r C : NNReal, 0 < r ∧ 0 < C ∧ HolderWith C r (semigroupApply K t f) := by
  sorry

end OMA.S_mo_356455
