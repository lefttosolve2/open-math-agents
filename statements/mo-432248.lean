import Mathlib

/-!
# Local wavefront separation does not guarantee a tempered Bony remainder

Lozio
Source https://mathoverflow.net/questions/432248 by Gary Moon.

We answer the explicit Hörmander question in the global topology S′
specified in the post. Take both inputs equal to a smooth nonnegative
L¹ function on the real line. These are tempered and have empty ordinary
wavefront sets. Nevertheless even the square truncations of the resonant
sum diverge on a single test. There is no claim of failure in D′.

We prove the obstruction for any strictly positive continuous weight ψ.
In particular one can fix the Schwartz test exp(-x²) before choosing u.
Use real inhomogeneous dyadic blocks D, absorbing the initial low term
in block zero. Keep only the following standard properties as hypotheses,
so the result is independent of the particular smooth cutoff.

* The low cutoffs converge uniformly on compact intervals to u. For the
  usual smooth dyadic partition these are convolutions with dilates of
  a Schwartz kernel of integral one. Use uniform continuity on a larger
  interval for small shifts and the L¹ norm times the supremum of the
  kernel tail for large shifts.
* The weighted block products are integrable (each fixed block of an
  L¹ function is bounded, and the Schwartz test is integrable).
* The two separated sums together are bounded on this test. This is the
  paraproduct convergence recalled in the question. Indeed at top index
  p these products have spectrum in an annulus of size 2^p. Their L¹
  norm is O(2^p) by the L¹ and supremum bounds of the two cutoffs.
  Testing against a slightly enlarged annular cutoff of a Schwartz test
  gives decay to every order, hence an absolutely summable bound.

No boundedness or convergence of comparable-frequency terms is assumed.
-/

namespace OMA.S_mo_432248
open MeasureTheory Set Filter
open scoped ContDiff

abbrev Blocks := ℕ → ℝ → ℝ

noncomputable def low (D : Blocks) (n : ℕ) (x : ℝ) :=
  ∑ p ∈ Finset.range n, D p x

noncomputable def nearSum (ψ : ℝ → ℝ) (D : Blocks) (n : ℕ) :=
  ∑ p ∈ Finset.range n, ∑ q ∈ Finset.range n,
    if p ≤ q + 2 ∧ q ≤ p + 2 then ∫ x, ψ x * D p x * D q x else 0

noncomputable def farSum (ψ : ℝ → ℝ) (D : Blocks) (n : ℕ) :=
  ∑ p ∈ Finset.range n, ∑ q ∈ Finset.range n,
    if p ≤ q + 2 ∧ q ≤ p + 2 then 0 else ∫ x, ψ x * D p x * D q x

theorem main : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ x, 0 < ψ x) →
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ Integrable u ∧ (∀ x, 0 ≤ u x) ∧
      ∀ D : Blocks,
        (∀ a b, TendstoUniformlyOn (low D) u atTop (Icc a b)) →
        (∀ p q, Integrable (fun x => ψ x * D p x * D q x)) →
        BddAbove (range (farSum ψ D)) →
        Tendsto (nearSum ψ D) atTop atTop := by
  sorry

end OMA.S_mo_432248
