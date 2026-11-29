import Mathlib

/-!
# Unbounded coin-flipping degree for cubic polynomials with opposite endpoint values

Source: https://mathoverflow.net/questions/448538, question 1.

Even among cubics with `p(0)=0`, `p(1)=1` and `0<p(x)<1`
for every `0<x<1`, no uniform upper bound on the degree of a
Bernstein representation with all coefficients in `[0,1]` exists.
-/
namespace OMA.S_mo_448538
open Polynomial Finset

noncomputable def boundedBernstein (p : Polynomial ℝ) (n : ℕ) : Prop :=
  ∃ b : ℕ → ℝ, (∀ k ≤ n, b k ∈ Set.Icc (0 : ℝ) 1) ∧
    p = ∑ k ∈ range (n+1), C (b k) * bernsteinPolynomial ℝ n k

theorem main : ∀ N : ℕ, ∃ p : Polynomial ℝ,
    p.natDegree = 3 ∧ p.eval 0 = 0 ∧ p.eval 1 = 1 ∧
    (∀ x ∈ Set.Ioo (0:ℝ) 1, p.eval x ∈ Set.Ioo (0:ℝ) 1) ∧
    (∀ n ≤ N, ¬ boundedBernstein p n) := by
  sorry

end OMA.S_mo_448538
