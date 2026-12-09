import Mathlib

/-!
# Sharp upper bound for sum_{d <= x} a_d F(x/d)
Source: https://mathoverflow.net/questions/369865
The asker has a sequence a_d with sum_{d<=N} |a_d| << sqrt N and a function F with
F(N) << N (log N)^(-c), c > 1, and asks for upper bounds on f(x) = sum_{d<=x} a_d F(x/d)
sharper than Axer's f(x) = o(x).
Claim (first conjunct): f(x) << x (log x)^(-c) (the same decay as F itself).
Here F is assumed bounded on [1,2) (needed for F(x/d) to make sense for d close to x).
Sharpness (second conjunct): for a_d = [d = 1] the hypotheses hold and f(x) = x/(log x)^c exactly,
so the exponent c cannot be improved.
-/

namespace OMA.S_mo_369865

theorem main : ∀ c : ℝ, 1 < c →
    (∀ (a : ℕ → ℝ) (F : ℝ → ℝ),
      (∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∑ d ∈ Finset.Icc 1 N, |a d| ≤ C * Real.sqrt N) →
      (∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → |F N| ≤ C * N / (Real.log N) ^ c) →
      (∃ B : ℝ, ∀ N : ℝ, 1 ≤ N → N < 2 → |F N| ≤ B) →
      ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, a d * F (x / d)| ≤ K * x / (Real.log x) ^ c) ∧
    (∃ (a : ℕ → ℝ) (F : ℝ → ℝ),
      (∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∑ d ∈ Finset.Icc 1 N, |a d| ≤ C * Real.sqrt N) ∧
      (∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → |F N| ≤ C * N / (Real.log N) ^ c) ∧
      (∃ B : ℝ, ∀ N : ℝ, 1 ≤ N → N < 2 → |F N| ≤ B) ∧
      ∀ x : ℝ, 2 ≤ x →
        ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, a d * F (x / d) = x / (Real.log x) ^ c) := by
  sorry

end OMA.S_mo_369865
