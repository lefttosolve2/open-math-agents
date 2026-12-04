import Mathlib

/-!
# Green's formula for a Markov process

Source: https://mathoverflow.net/questions/83941
Credit: @bufoproover

Let X be a discrete-time Markov process on a Polish space S with its Borel
σ-algebra. Its one-step transition kernel P assigns to x and B the probability
that X₁ belongs to B when X starts at x at time zero. The process is
time-reversible if there is a probability measure μ such that, for all Borel
sets A and B, the integral of P(x, B) over A against μ equals the integral of
P(x, A) over B against μ.

The gradient is ∇ₓᵧf = f(y) − f(x), and the discrete-time Laplacian Δf(x)
is the integral of f(y) against P(x, dy) minus f(x), equivalently the
integral of ∇ₓᵧf against P(x, dy). In the reversible case, the localized
Green formula expresses the integral of Δf(x)g(x) over A against the
detailed-balance measure as minus one half of the gradient-product integral
over A × A plus the boundary integral of ∇ₓᵧf g(x) over A × Aᶜ.

The question asks for an analogue when X is not time-reversible. The
affirmative statement is for every Borel set A, any probability measure π
without a stationarity assumption, and bounded Borel-measurable real-valued
functions f and g. There is no countability restriction on S. All integrals
of real-valued functions are Bochner integrals. Write M(dx, dy) = π(dx)P(x, dy)
and let Mᵀ be its pushforward under coordinate swap. The interior and
boundary terms use M. The analogue adds one half of the difference between
the integrals of ∇ₓᵧf (g(x) + g(y)) / 2 over A × A against M and Mᵀ, in
that order. This correction vanishes when π satisfies detailed balance.
-/

namespace OMA.S_mo_83941

open MeasureTheory ProbabilityTheory

def gradient {S : Type*} (f : S → ℝ) (z : S × S) : ℝ :=
  f z.2 - f z.1

noncomputable def laplacian {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (f : S → ℝ) (x : S) : ℝ :=
  (∫ y, f y ∂(P x)) - f x

theorem main :
    ∀ {S : Type*} [TopologicalSpace S] [PolishSpace S]
      [MeasurableSpace S] [BorelSpace S]
      (P : Kernel S S) [IsMarkovKernel P]
      (hNonreversible : ¬ ∃ μ : Measure S, IsProbabilityMeasure μ ∧ P.IsReversible μ)
      (π : Measure S) [IsProbabilityMeasure π]
      (A : Set S) (hA : MeasurableSet A)
      (f g : S → ℝ) (hf : Measurable f) (hg : Measurable g)
      (hfBound : ∃ C : ℝ, ∀ x, |f x| ≤ C)
      (hgBound : ∃ C : ℝ, ∀ x, |g x| ≤ C),
      let M := π.compProd P
      let MT : Measure (S × S) := Measure.map Prod.swap M
      let q : S × S → ℝ := fun z => gradient f z * ((g z.1 + g z.2) / 2)
      (∫ x in A, laplacian P f x * g x ∂π) =
        -(1 / 2 : ℝ) * (∫ z in Set.prod A A, gradient f z * gradient g z ∂M) +
        ((∫ z in Set.prod A A, q z ∂M) - (∫ z in Set.prod A A, q z ∂MT)) / 2 +
        (∫ z in Set.prod A (Aᶜ), gradient f z * g z.1 ∂M) := by
  sorry

end OMA.S_mo_83941
