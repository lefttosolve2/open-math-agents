import Mathlib

/-!
# McGarvey's conjecture on the hypercube line-picking integrand at zero

Sources: https://oeis.org/A103990 and https://oeis.org/A103991 (OEIS Foundation,
CC BY-SA 4.0), E. W. Weisstein, https://mathworld.wolfram.com/HypercubeLinePicking.html
and the linked notebook HypercubeLinePicking.nb, Michael Trott's
cubeDistanceIntegrand. Conjecture by Gerald McGarvey.
Credit: @czm111111

Use Trott's particular integrand, before evaluating any integral. Scale
by sqrt(pi) and write E = exp(-x^2), G = sqrt(pi) erf(x)/2. His input is
1/x^2 - V^n/x^(2n+2) with V = E - 1 + 2xG. The notebook expands the input,
replaces each term A/x^k for k ≥ 2 by A'/((k-1)x^(k-1)), repeats, and
removes the Laurent principal part at zero. For a constant numerator the
derivative is zero, giving the same endpoint as principal-part removal.

The following definitions evaluate that algorithm over the rationals.
For A = E^a G^b use E' = -2xE and G' = E. At pole order 0 the constant
term is 1 just when b = 0. At pole order 1 the constant term is 1 just
when b = 1, since G = x + O(x^3) and E is even with E(0) = 1.
The expansion of V is performed one factor at a time. Starting from
2n+2 its pole argument never underflows during expansion.
-/

namespace OMA.S_oeis_a103990

/-- Scaled algorithm applied to E^a G^b / x^k. -/
def term : ℕ → ℕ → ℕ → ℚ
  | 0, _, b => if b = 0 then 1 else 0
  | 1, _, b => if b = 1 then 1 else 0
  | k + 2, a, b =>
    ((b : ℚ) * term (k + 1) (a + 1) (b - 1) - 2 * a * term k a b) / ((k : ℚ) + 1)

/-- Linear expansion of V^n E^a G^b / x^k before reduction. -/
def expand : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, k, a, b => term k a b
  | n + 1, k, a, b =>
    expand n k (a + 1) b - expand n k a b + 2 * expand n (k - 1) a (b + 1)

/-- The endpoint sqrt(pi) I(n,0). -/
def endpoint (n : ℕ) : ℚ := term 2 0 0 - expand n (2*n + 2) 0 0

def a (n : ℕ) : ℤ := (endpoint n).num

def b (n : ℕ) : ℕ := (endpoint n).den

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℚ) / (b n : ℚ) =
      (2/3 : ℚ) * ((n : ℚ)^3 - (n : ℚ)^2 + 2 * n + 1) / (2 * (n : ℚ) + 1) := by
  sorry

end OMA.S_oeis_a103990
