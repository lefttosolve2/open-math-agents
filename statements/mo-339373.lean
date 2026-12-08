import Mathlib

/-!
# Connes' function S(n, pi/2) differs from the prime counting function by a bounded amount
Source: https://mathoverflow.net/questions/339373
Connes (Around Wilson's theorem) introduced S(n,x) = sum_{i=1}^n sin^2((i-1)! x / i) and showed
that the integer part of S(n, pi/2) is pi(n). The asker wants a bound on S(n,x), or the prime number
theorem from S(n, pi/2). The claim below is the quantitative form at x = pi/2: for every n >= 1,
|S(n, pi/2) - pi(n)| <= 2, so S(n, pi/2) = pi(n) + O(1) and the prime number theorem for S(n, pi/2)
is equivalent to the usual one. The proof uses Wilson's theorem termwise.
-/

namespace OMA.S_mo_339373

/-- Connes' function `S(n,x) = ∑_{i=1}^n sin²((i-1)! x / i)`. -/
noncomputable def S (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, Real.sin (((i - 1).factorial : ℝ) * x / i) ^ 2

theorem main : ∀ n : ℕ, 1 ≤ n →
    |S n (Real.pi / 2) - (Nat.primeCounting n : ℝ)| ≤ 2 := by
  sorry

end OMA.S_mo_339373
