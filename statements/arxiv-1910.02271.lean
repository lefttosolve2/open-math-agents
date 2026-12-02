import Mathlib

/-!
# Nonconvergence for complex sampling Jacobi matrices

Source: https://arxiv.org/abs/1910.02271, Petr Blaschke and František Štampach, §5.
Credit: @marcusbuffett

The question is whether the empirical eigenvalue measures of the matrices
in (43) have a weak limit for arbitrary continuous complex coefficients on
`[0,1]`. The paper identifies their characteristic polynomials with (44).
Weak convergence requires convergence of integrals of every bounded
continuous real test function. The theorem states a counterexample in this
form, using continuous restrictions of two functions defined on all of ℝ.
-/

open Polynomial Complex Filter
open scoped Topology BigOperators

namespace OMA.S_arxiv_1910_02271
noncomputable section

/-- The monic characteristic polynomial of the leading (k)-by-(k) block,
computed by the paper's three-term recurrence (44). -/
def sampled (a b : ℝ → ℂ) (n : ℕ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X - C (b (1 / n))
  | k + 2 => (X - C (b ((k + 2 : ℝ) / n))) * sampled a b n (k + 1) -
      C (a ((k + 1 : ℝ) / n) ^ 2) * sampled a b n k

/-- The integral against the normalized root-counting measure,
with roots counted with algebraic multiplicity. -/
def rootAverage (p : ℂ[X]) (n : ℕ) (f : ℂ → ℝ) : ℝ :=
  (p.roots.map f).sum / n

/-- Negative answer to the weak-limit question of §5, witnessed by a bounded
continuous real test function whose root averages have no limit. -/
theorem main :
    ∃ a b : ℝ → ℂ, ContinuousOn a (Set.Icc 0 1) ∧ ContinuousOn b (Set.Icc 0 1) ∧
      ∃ f : ℂ → ℝ, Continuous f ∧ (∃ B : ℝ, ∀ z, |f z| ≤ B) ∧
        ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => rootAverage (sampled a b n n) n f) atTop (𝓝 L) := by
  sorry

end
end OMA.S_arxiv_1910_02271
