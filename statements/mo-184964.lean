import Mathlib

/-!
# Distribution of the number of real common zeros of Gaussian polynomials

Source https://mathoverflow.net/questions/184964 (Igor Rivin).
Lozio

We determine every tail probability by iterated monotone limits of finite
sums and products of one-dimensional Gaussian interval probabilities.
The finite tests involve only powers, arithmetic and comparisons when
the dense sequence enumerates rational vectors. No choice of a
degree-dependent variance model is required.

The parameter N is the number of variables and equations. Each row has
d monomial slots with arbitrary exponents. Zero variances allow padding
and missing monomials. Distinct real points are counted without
multiplicity. The formula works even without almost sure finiteness.
-/

namespace OMA.S_mo_184964

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

abbrev Point (N : ℕ) := Fin N → ℝ
abbrev Index (N d : ℕ) := Fin N × Fin d
abbrev Coeff (N d : ℕ) := Index N d → ℝ
abbrev Expo (N d : ℕ) := Index N d → Fin N → ℕ
abbrev Tuple (N k : ℕ) := Fin k → Point N
abbrev Trial (N d k : ℕ) := Coeff N d × Tuple N k

variable {N d k : ℕ}

noncomputable def monoTerm (e : Expo N d) (i : Index N d) (x : Point N) : ℝ :=
  ∏ j, x j ^ (e i j)

noncomputable def equation (e : Expo N d) (a : Coeff N d) (x : Point N) (i : Fin N) : ℝ :=
  ∑ j : Fin d, a (i,j) * monoTerm e (i,j) x

def atLeast (e : Expo N d) (k : ℕ) : Set (Coeff N d) :=
  {a | ∃ x : Tuple N k, Function.Injective x ∧ ∀ t i, equation e a (x t) i = 0}

noncomputable def law (v : Index N d → ℝ≥0) : Measure (Coeff N d) :=
  Measure.pi (fun i => gaussianReal 0 (v i))

noncomputable def tol (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

def separated (R : ℕ) (x : Tuple N k) : Prop :=
  ‖x‖ < (R : ℝ) ∧ ∀ i j, i ≠ j → tol R < dist (x i) (x j)

noncomputable def residual (e : Expo N d) (z : Trial N d k) : ℝ :=
  ∑ t, ∑ i, |equation e z.1 (z.2 t) i|

noncomputable def scale (e : Expo N d) (x : Tuple N k) : ℝ :=
  1 + ∑ t, ∑ i : Fin N, ∑ j : Fin d, |monoTerm e (i,j) (x t)|

open Classical in
noncomputable def radius (e : Expo N d) (R m : ℕ) (z : Trial N d k) : ℝ :=
  if separated R z.2 then (tol m - residual e z) / scale e z.2 else 0

/-- Inclusion-exclusion using only univariate Gaussian probabilities.
The finite intersection on each coordinate is an open interval or empty. -/
noncomputable def approx (e : Expo N d) (v : Index N d → ℝ≥0)
    (z : ℕ → Trial N d k) (R m L : ℕ) : ℝ :=
  ∑ u ∈ (Finset.range L).powerset with u.Nonempty,
    (-1 : ℝ) ^ (u.card + 1) * ∏ i : Index N d,
      (gaussianReal 0 (v i)).real
        (⋂ t ∈ u, Metric.ball ((z t).1 i) (radius e R m (z t)))

theorem main : ∀ (N d k : ℕ), 0 < N → 0 < d → ∀ (e : Expo N d)
    (v : Index N d → ℝ≥0) (z : ℕ → Trial N d k), DenseRange z →
    MeasurableSet (atLeast e k) ∧
    law v (atLeast e k) = ⨆ R : ℕ, ⨅ m : ℕ, ⨆ L : ℕ, ENNReal.ofReal (approx e v z R m L) := by
  sorry

end OMA.S_mo_184964
