import Mathlib

/-!
# Exponential sum of primes

Source: https://mathoverflow.net/questions/227809
Credit: @sebastianbachmaier

The whole post (MathOverflow 227809, read through the public API on 30 November 2026, when it
had no answer) reads:
  Fix $\alpha \notin \mathbb{Q}$. I would like to know a reference that shows
  $$\mathbb{E}_{n\leq N} \Lambda(n) e^{2\pi i \alpha n} \to 0,$$ as $N$ tends to infinity.
  I am familiar with Vinagradov's estimate, which seemingly does not directly imply this.

What is stated: the assertion for which the post asks a reference: for every irrational real
number α, the averages (1/N) Σ_{n=1}^{N} Λ(n) e^{2πiαn} tend to 0 as N tends to infinity, where Λ
is the von Mangoldt function. The post asks where this is shown, not whether it is true; the
statement is the mathematical content of the request.

Reading choices:
* α is a real number that is not rational (`Irrational α`).
* E_{n ≤ N} is the average over the integers 1 ≤ n ≤ N: the sum over `Finset.Icc 1 N` divided by
  N. (Whether n = 0 is included makes no difference, Λ(0) = 0; for N = 0 the value is 0 / 0 = 0 in
  Lean, and only large N matter.)
* Λ is Mathlib's `ArithmeticFunction.vonMangoldt` (log p at the powers p^k, k ≥ 1, of a prime
  p, and 0 elsewhere), and the limit is taken in the complex numbers.

This is a known theorem (Vinogradov's estimate for exponential sums over primes together with
Dirichlet's approximation theorem and the prime number theorem in arithmetic progressions; see
Davenport, Multiplicative Number Theory, chapters 25 and 26). No formal proof is known to me.
-/

namespace OMA.S_mo_227809

/-- For every irrational real `α`, the averages `(1/N) Σ_{n=1}^{N} Λ(n) e^{2πiαn}` tend to `0`
as `N → ∞`. -/
theorem main :
    ∀ α : ℝ, Irrational α →
      Filter.Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.Icc 1 N,
              (ArithmeticFunction.vonMangoldt n : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))) /
            (N : ℂ))
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_227809
