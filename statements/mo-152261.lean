import Mathlib

/-!
# Discontinuous test functions in a weighted sieve sum

Source: https://mathoverflow.net/questions/152261
Credit: @pq321

The question asks whether the stated error can be uniform over weights allowing
finitely many discontinuities. In sieve dimension one take gamma(p) = 1, so
the singular series is one and the main term is log z times the integral.
The counterexample below works for arbitrary sampling coefficients, including
the sieve coefficients. The cutoff and the weight may depend on the proposed
uniform error bound.
-/

open Set Filter MeasureTheory
open scoped Topology
namespace OMA.S_mo_152261

theorem main (B : ℝ) (N : ℕ) (a : ℕ → ℝ) :
    ∃ z : ℕ, N ≤ z ∧ 2 ≤ z ∧ ∃ G : ℝ → ℝ,
      (∃ s : Finset ℝ, ∀ x ∉ s, G =ᶠ[𝓝 x] fun _ ↦ G x) ∧
      (∀ x, |G x| + |deriv G x| ≤ 1) ∧
      B < |(∑ d ∈ Finset.Ico 1 z, a d * G (Real.log d / Real.log z)) -
        Real.log z * ∫ x in (0 : ℝ)..1, G x| := by
  sorry

end OMA.S_mo_152261
