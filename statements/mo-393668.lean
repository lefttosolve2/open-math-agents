import Mathlib

/-!
# The central wave and the apparent peak progression for the weight-26 L-function

Source: https://mathoverflow.net/questions/393668 (LeechLattice)
Credit: @asternberg

Use the normalized level-one cusp eigenform Δ E₁₄ = (E₄³−E₆²) E₄² E₆ / 1728.
The sign of the functional equation is i^26 = −1, so splitting the Mellin
integral at 1 gives a sine transform. The factor 2 in the question's
completed function cancels in undoing the completion.

The question seeks an explanation of a finite plot. Give a uniform central
wave test, convergent error bars for arbitrary ordinates and an interior-peak
test using only the finite approximants. The model wave replaces the cusp
form on the positive axis by its first exponential minus its modular reflection.
Its Mellin transform gives a unit sinusoid of twice the gamma phase.
-/

namespace OMA.S_mo_393668

open Finset Real Set MeasureTheory
noncomputable section

def series (d : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else c * ∑ m ∈ n.divisors, (m : ℝ)^d

def conv (f g : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range (n+1), f j * g (n-j)

def P := series 3 240
def Q := series 5 (-504)
def delta (n : ℕ) := (conv (conv P P) P n - conv Q Q n) / 1728
def coeff := conv delta (conv (conv P P) Q)

def gain (t : ℝ) : ℝ :=
  let s : ℂ := 13 + t * Complex.I
  2 * (Complex.exp (log (2*π) * s) / Complex.Gamma s).re

def kernel (j : ℕ) (y : ℝ) := exp (-(2*π)*(j+1)*y) * y^12
def summand (j : ℕ) (t : ℝ) :=
  coeff (j+1) * ∫ y in Ioi (1:ℝ), kernel j y * sin (t * log y)

def plot (t : ℝ) := gain t * ∑' j : ℕ, summand j t
def approx (N : ℕ) (t : ℝ) := gain t * ∑ j ∈ range N, summand j t
def tail (N : ℕ) := (10:ℝ)^22 * exp (-3)^N / (1 - exp (-3))
def err (N : ℕ) (t : ℝ) := |gain t| * tail N

def model (y : ℝ) := kernel 0 y - y ^ (-14 : ℝ) * exp (-(2*π)/y)

def wave (t : ℝ) := gain t * ∫ y in Ioi (1:ℝ), model y * sin (t * log y)

def discrepancy (N : ℕ) :=
  ∫ y in Ioi (1:ℝ), |(∑ j ∈ range N, coeff (j+1) * kernel j y) - model y|

theorem main : Continuous plot ∧ ∀ N : ℕ, 128 ≤ N →
    (∀ t, |plot t - approx N t| ≤ err N t) ∧
    (∀ t, |plot t - wave t| ≤ |gain t| * (tail N + discrepancy N)) ∧
    ∀ a b c : ℝ, a < b → b < c →
      approx N a + err N a < approx N b - err N b →
      approx N c + err N c < approx N b - err N b →
      ∃ x ∈ Ioo a c, IsLocalMax plot x ∧ approx N b - err N b ≤ plot x := by
  sorry

end
end OMA.S_mo_393668
