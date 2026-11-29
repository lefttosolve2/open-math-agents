import Mathlib

/-!
# A307977: coefficients of f'(t)/f(t), f(t) = Σ_{p prime} t^p, and the root of f

Source: https://oeis.org/A307977
Credit: @lightsmite

A307977 is the expansion of f'(t)/f(t) = Σ_{n ≥ -1} a(n) t^n, where f(t) = Σ_{p prime} t^p
(so a(-1) = 2, a(0) = 1, a(1) = -1, a(2) = 4, ...).

Conjectures (OEIS, %F lines):
- Conjecture 1: lim_{n->infinity} a(n)/a(n+1) = -0.629233... = gamma (A078756).
- Conjecture 2: -0.629233... is a root of f(t).
- Conjecture 3 (stated there as a consequence of Conjecture 2): it is also a root of
  H(t) = Σ_{n ≥ 1} π(n) t^n = f(t)/(1 - t).
A078756 is defined as the decimal expansion of -x, "where x is the unique nonzero real solution to
Sum_{p prime} x^p = 0".

Formalization notes:
- Write f(t) = t² Q(t) and f'(t) = t P(t) with P(t) = Σ_p p t^(p-2), Q(t) = Σ_p t^(p-2), Q(0) = 1.
  Then f'/f = t⁻¹ P/Q, so with B = P/Q = Σ_k b(k) t^k we get a(n) = b(n + 1) for n ≥ -1.
  `b` is defined by the coefficient recursion of Q·B = P:
  b(k) = P_k - Σ_{j<k} Q_{k-j} b(j). Here `a n = b (n + 1)` for `n : ℕ` (the term a(-1) = b 0 = 2
  plays no role in the limit). The definitions reproduce the listed data 2, 1, -1, 4, -5, 11, -16,
  22, -37, 67, ... (40 terms checked numerically, the first 20 also by `#eval` of `b`).
- "x is a real solution of Σ_p x^p = 0" is `HasSum (fun p : Nat.Primes => x ^ (p : ℕ)) 0`; for
  real series `HasSum` means (absolute) convergence, which holds exactly for |x| < 1, the region
  where f is defined.
- The constant gamma = -0.629233... of Conjectures 1 and 2 is A078756's x: the statement asserts
  that a nonzero real root γ of f exists and is the only one (A078756's definition, which also
  makes Conjecture 2 explicit) and that a(n)/a(n+1) → γ (Conjecture 1). Conjecture 3 follows from
  Conjecture 2 via H = f/(1 - t) and is not stated separately. The decimal digits are not
  restated: A078756 defines them as those of this root. Division is real division (`x / 0 = 0`).
-/

namespace OMA.S_oeis_a307977

/-- Coefficient of t^k in P(t) = Σ_{p prime} p t^(p-2). -/
def P (k : ℕ) : ℤ := if (k + 2).Prime then ((k + 2 : ℕ) : ℤ) else 0

/-- Coefficient of t^k in Q(t) = Σ_{p prime} t^(p-2) (so Q 0 = 1). -/
def Q (k : ℕ) : ℤ := if (k + 2).Prime then 1 else 0

/-- Coefficients of B = P / Q, via the recursion of Q · B = P (Q 0 = 1). -/
def b (k : ℕ) : ℤ := P k - ∑ j : Fin k, Q (k - j) * b j
termination_by k
decreasing_by exact j.isLt

/-- A307977(n) = b(n + 1), the coefficient of t^n in f'(t)/f(t), for n ≥ 0. -/
def a (n : ℕ) : ℤ := b (n + 1)

theorem main :
    ∃ γ : ℝ, γ ≠ 0 ∧ HasSum (fun p : Nat.Primes => γ ^ (p : ℕ)) 0 ∧
      (∀ x : ℝ, x ≠ 0 → HasSum (fun p : Nat.Primes => x ^ (p : ℕ)) 0 → x = γ) ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n + 1) : ℝ)) Filter.atTop (nhds γ) := by
  sorry

end OMA.S_oeis_a307977
