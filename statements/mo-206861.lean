import Mathlib

/-!
# MathOverflow 206861: independent symmetric 3-valued random variables in Lp

Source: https://mathoverflow.net/questions/206861
Credit: @YevhenDiachenko0

The post quotes a paper (for `1 < p < 2`) that views the span of `n` independent symmetric
3-valued random variables as a subspace of `ℓ_p^{3^n}`. Questions 1 and 3 of the post ask for
references. Question 2, formalized here, is the mathematical one: the asker accepts that the span
lies in the `L_p`-span of the characteristic functions of `3^n` pairwise disjoint subsets of
`[0,1]` and asks why that span is isometrically isomorphic to a subspace of `ℓ_p^{3^n}` (or even
just isomorphic).

Formalization: `A k` (`k : Fin (3^n)`) are pairwise disjoint measurable subsets of `[0,1]`
(Lebesgue measure). An element of the span is `∑ k, c k * 1_{A k}`; its `L_p[0,1]` norm to the
power `p` is `∫ x in [0,1], |∑ k, c k * 1_{A k}(x)| ^ p`, and the `ℓ_p^{3^n}` norm of a vector `y`
to the power `p` is `∑ k, |y k| ^ p` (real powers). `main` gives a linear map `T` on coefficient
vectors with `‖∑ k, c k * 1_{A k}‖_p ^ p = ‖T c‖_p ^ p` for all `c`. Such a `T` vanishes exactly
on the coefficient vectors of the zero function, so it induces a well defined linear isometric
embedding of the span into `ℓ_p^{3^n}`.
-/

namespace OMA.S_mo_206861

open MeasureTheory

theorem main : ∀ (p : ℝ), 1 < p → p < 2 → ∀ (n : ℕ) (A : Fin (3 ^ n) → Set ℝ),
    (∀ k, MeasurableSet (A k)) → (∀ k, A k ⊆ Set.Icc (0 : ℝ) 1) →
    (∀ k l, k ≠ l → Disjoint (A k) (A l)) →
    ∃ T : (Fin (3 ^ n) → ℝ) →ₗ[ℝ] (Fin (3 ^ n) → ℝ), ∀ c : Fin (3 ^ n) → ℝ,
      ∫ x in Set.Icc (0 : ℝ) 1, |∑ k, c k * (A k).indicator (fun _ => (1 : ℝ)) x| ^ p
        = ∑ k, |T c k| ^ p := by
  sorry

end OMA.S_mo_206861
