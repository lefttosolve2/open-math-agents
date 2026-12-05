import OMAStatements.S_arxiv_2504_19330
import Mathlib

/-!
Soundness of a sum-of-squares certificate. A sum of squares has nonnegative values, so the
remainder `l - ∑ p i * w i` (resp. `l - ε - ∑ p i * w i`) has nonnegative values in both cases of
the hypothesis. At a point where every `w i` is nonnegative, each `p i * w i` is nonnegative, and
`l` is the sum of the remainder, of these products, and of `ε` in the second claim.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19330.main := by
  intro n I w l
  have hsos : ∀ q : MvPolynomial (Fin n) ℝ, OMA.S_arxiv_2504_19330.IsSOS q →
      ∀ x, 0 ≤ MvPolynomial.eval x q := by
    rintro q ⟨k, s, rfl⟩ x
    rw [map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [map_pow]
    exact sq_nonneg _
  have hrest : ∀ q : MvPolynomial (Fin n) ℝ,
      ((∀ x, 0 ≤ MvPolynomial.eval x q) ∨ OMA.S_arxiv_2504_19330.IsSOS q) →
      ∀ x, 0 ≤ MvPolynomial.eval x q := by
    rintro q (h | h) x
    · exact h x
    · exact hsos q h x
  have hprod : ∀ (p : Fin I → MvPolynomial (Fin n) ℝ),
      (∀ i, OMA.S_arxiv_2504_19330.IsSOS (p i)) → ∀ x,
      (∀ i, 0 ≤ MvPolynomial.eval x (w i)) → 0 ≤ ∑ i, MvPolynomial.eval x (p i * w i) := by
    intro p hp x hx
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_mul]
    exact mul_nonneg (hsos _ (hp i) x) (hx i)
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hq⟩ x hx
    have h1 := hrest _ hq x
    rw [map_sub, map_sum] at h1
    have h2 := hprod p hp x hx
    linarith
  · rintro ⟨ε, p, hε, hp, hq⟩ x hx
    have h1 := hrest _ hq x
    rw [map_sub, map_sub, map_sum, MvPolynomial.eval_C] at h1
    have h2 := hprod p hp x hx
    linarith
