import Mathlib

/-!
# A differential exponential for non-Gaussian Gram–Charlier series

Source: https://mathoverflow.net/questions/88044
Credit: @woud420

Work formally, as requested in the question. Write a weighted polynomial
as w times p and act on its polynomial coordinate p. In particular, the
initial density w has coordinate 1. We use g = exp and D_j = R^j where
R raises the orthogonal polynomials. R is locally finite in derivative
order, with a common finite cutoff for all computations through order N.
No derivative of w is taken. For the semicircle take the Chebyshev U
polynomials, so each term still vanishes at the two endpoints after
multiplication by the weight.

The logarithm here is relative to the chosen basis. It is the series K
with zero constant and exp K = ∑ c_n t^n. Allowing unnormalized P makes
the division by its squared norm explicit. For orthonormal P the c_n
are precisely the expectations in the question. Matching moments at
every truncation is a finite assertion, with no convergence assumption.
-/

namespace OMA.S_mo_88044

open Polynomial MeasureTheory

/-- Hasse derivative j is the ordinary j-th derivative divided by j factorial. -/
noncomputable def raising (q : ℕ → ℝ[X]) (N : ℕ) : Module.End ℝ ℝ[X] :=
  ∑ j ∈ Finset.range (N + 1), (LinearMap.mul ℝ ℝ[X] (q j)).comp (hasseDeriv j)

/-- The series ∑ k_j t^j R^j, in the ring of polynomial endomorphisms. -/
noncomputable def generator (K : PowerSeries ℝ) (R : Module.End ℝ ℝ[X]) :
    PowerSeries (Module.End ℝ ℝ[X]) :=
  PowerSeries.mk fun j => PowerSeries.coeff j K • R ^ j

/-- Coefficient n of the operator exponential acting on 1. When k₀ = 0
the m-th power contributes nothing for m greater than n. -/
noncomputable def term (K : PowerSeries ℝ) (R : Module.End ℝ ℝ[X]) (n : ℕ) : ℝ[X] :=
  (∑ m ∈ Finset.range (n + 1), (m.factorial : ℝ)⁻¹ •
    PowerSeries.coeff n (generator K R ^ m)) (1 : ℝ[X])

def Expansion (P q : ℕ → ℝ[X]) (c : ℕ → ℝ) (K : PowerSeries ℝ) : Prop :=
  K.constantCoeff = 0 ∧ PowerSeries.subst K (PowerSeries.exp ℝ) = PowerSeries.mk c ∧
    ∀ N n : ℕ, n ≤ N → term K (raising q N) n = c n • P n

/-- Moment coefficients for reference law μ and target law ν. -/
noncomputable def moments (P : ℕ → ℝ[X]) (μ ν : Measure ℝ) (j : ℕ) : ℝ :=
  (∫ x, (P j).eval x ∂ν) / (∫ x, (P j).eval x * (P j).eval x ∂μ)

def AdmitsExpansion (P : ℕ → ℝ[X]) : Prop :=
  ∃ q : ℕ → ℝ[X],
    (∀ j, (q j).natDegree ≤ j + 1) ∧
    (∀ N j, j ≤ N → raising q N (P j) = P (j + 1)) ∧
    (∀ c : ℕ → ℝ, c 0 = 1 → ∃! K, Expansion P q c K) ∧
    ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ i j, Integrable (fun x => (P i).eval x * (P j).eval x) μ) →
      (∀ i j, i ≠ j → (∫ x, (P i).eval x * (P j).eval x ∂μ) = 0) →
      (∀ i, 0 < ∫ x, (P i).eval x * (P i).eval x ∂μ) →
      (∀ i, Integrable (fun x => (P i).eval x) ν) →
      ∃ K, Expansion P q (moments P μ ν) K ∧
        ∀ N j, j ≤ N →
          (∫ x, (∑ n ∈ Finset.range (N + 1), (term K (raising q N) n).eval x) *
            (P j).eval x ∂μ) = ∫ x, (P j).eval x ∂ν

theorem main :
    (∀ P : ℕ → ℝ[X], P 0 = 1 → (∀ n, (P n).natDegree = n) → AdmitsExpansion P) ∧
    AdmitsExpansion (fun n => Chebyshev.U ℝ (n : ℤ)) := by
  sorry

end OMA.S_mo_88044
