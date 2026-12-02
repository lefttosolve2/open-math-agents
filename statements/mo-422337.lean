import Mathlib

/-! Source: https://mathoverflow.net/questions/422337 -/

open scoped BigOperators

namespace OMA.S_mo_422337

noncomputable section

/-- Integer coefficients of the transformed derivative. The first index is the Airy
parameter, the second the derivative order, and the third the transformed order. -/
def coeff (n : ℕ) : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, 0 => (1 - (k : ℤ) * ((n : ℤ) - 1)) * coeff n k 0
  | k + 1, j + 1 =>
    (1 + (n : ℤ) * ((j : ℤ) + 1) - (k : ℤ) * ((n : ℤ) - 1)) *
      coeff n k (j + 1) + coeff n k j

/-- The falling factorial, evaluated at an integer. -/
def falling (t : ℤ) (j : ℕ) : ℤ :=
  ∏ i ∈ Finset.range j, (t - (i : ℤ))

/-- The numerator of the transformed derivative on the monomial of order t. -/
def symbol (n k : ℕ) (t : ℤ) : ℤ :=
  ∏ a ∈ Finset.range k, (1 + (n : ℤ) * t - (a : ℤ) * ((n : ℤ) - 1))

/-- The coefficients of the non-leading terms of the normalized Airy operator,
with the powers of minus the derivative extracted. -/
def airyCoefficient (n r : ℕ) : ℤ :=
  (-1 : ℤ) ^ (r + 1) * coeff n (n - 1) (n - 1 - r)

def gaugeCoordinate (m x : ℝ) : ℝ := m / (m + 1) * x ^ ((m + 1) / m)

def gaugeExponent (m : ℝ) (k j : ℕ) : ℝ := 1 / m + (m + 1) / m * j - k

def gaugeBasis (m : ℝ) (f : ℝ → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  m ^ j * x ^ gaugeExponent m k j * iteratedDeriv j f (gaugeCoordinate m x)

def gaugeLinearFactor (m : ℝ) (k j : ℕ) : ℝ := 1 + (m + 1) * j - m * k

/--
MathOverflow 422337 asks for a uniform description of the integer numerators
of the coefficients of the transformed higher Airy equation.

For n ≥ 2 and m = n − 1, the change of variables is
z = m/(m+1) * x^((m+1)/m), with the dependent variable x^(1/m) * f(z).
The first conjunct identifies the recurrence with the actual derivatives under
this change of variables. The other conjuncts give an independent formula and
check representative rows given in the question.
-/
theorem main :
    (∀ (n : ℕ), 2 ≤ n → ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ (k : ℕ) (x : ℝ), 0 < x →
        let m : ℝ := (n : ℝ) - 1
        m ^ k * iteratedDeriv k (gaugeBasis m f 0 0) x =
          ∑ j ∈ Finset.range (k + 1), (coeff n k j : ℝ) * gaugeBasis m f k j x) ∧
    (∀ (n k r : ℕ), r ≤ k →
      (n : ℤ) ^ r * (r.factorial : ℤ) * coeff n k r =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
          (r.choose ij.1 : ℤ) * ((-1) ^ ij.2 * symbol n k (ij.1 : ℤ))) ∧
    ([airyCoefficient 3 1, airyCoefficient 3 2] = [3, 1] ∧
      [airyCoefficient 6 1, airyCoefficient 6 2, airyCoefficient 6 3,
        airyCoefficient 6 4, airyCoefficient 6 5] = [15, 35, 315, 2324, 9576]) := by
  sorry

end

end OMA.S_mo_422337
