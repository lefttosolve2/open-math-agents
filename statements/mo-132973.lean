import Mathlib

/-!
# A negligible primality radius makes the prime counts at x and x + M(x) asymptotic

Source: https://mathoverflow.net/questions/132973

For n >= 2 let r0(n) be the least r <= n - 2 with n - r and n + r both prime (the fundamental primality
radius; Goldbach's conjecture says such r exists, and we do not need it: the least element of the empty
set is 0 in Lean and the claim is unconditional). Let M(x) = max over n <= x of r0(n). The asker's NFPR
conjecture says M(x) = O_eps(x^eps) for every eps > 0, and asks whether it follows that
pi(x + M(x)) / pi(x) tends to 1 (so pi(x + M(x)) ~ pi(x)).
The claim below answers this affirmatively: NFPR implies pi(x + M(x)) ~ pi(x), using only a Chebyshev
type lower bound for pi.
-/

namespace OMA.S_mo_132973

open Filter Topology

/-- The fundamental primality radius of `n`. -/
noncomputable def r0 (n : ℕ) : ℕ := sInf {r : ℕ | r ≤ n - 2 ∧ (n - r).Prime ∧ (n + r).Prime}

/-- `M x` is the maximum of `r0 n` for `n ≤ x`. -/
noncomputable def M (x : ℕ) : ℕ := (Finset.range (x + 1)).sup r0

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ, 3 ≤ x → (M x : ℝ) ≤ C * (x : ℝ) ^ ε) →
      Tendsto (fun x : ℕ => (Nat.primeCounting (x + M x) : ℝ) / (Nat.primeCounting x : ℝ))
        atTop (𝓝 1) := by
  sorry

end OMA.S_mo_132973
