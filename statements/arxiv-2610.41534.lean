import Mathlib

/-!
# Unimodality of a power times a linear factor
Iason Efraimidis, Adrián Llinares, and Alejandro Mas, Truncated Dirichlet
estimates for Bloch functions, Lemma 10. We prove the slightly stronger result
for every positive real exponent a; the paper is recovered by setting
 a = (n-1)/2 for an integer n ≥ 2.

Source: https://arxiv.org/abs/2610.41534, Lemma 10
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_41534

theorem main : ∀ a : ℝ, 0 < a →
    StrictMonoOn (fun x : ℝ => x ^ a * (1-x)) (Set.Icc 0 (a/(a+1))) ∧
    AntitoneOn (fun x : ℝ => x ^ a * (1-x)) (Set.Icc (a/(a+1)) 1) := by sorry

end OMA.S_arxiv_2610_41534