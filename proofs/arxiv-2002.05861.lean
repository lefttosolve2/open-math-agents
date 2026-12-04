import OMAStatements.S_arxiv_2002_05861
import Mathlib

/-!
Expanding the product gives denominator x τ = ∑ over subsets s of (∏ i ∈ s, -x i) * τ ^ |s|,
so its derivative D' is the termwise derivative. With D the denominator at t, the quotient rule
gives deriv (parameter x) t = (-D + t * D') / D ^ 2 and (parameter x t / t) ^ 2 = (D ^ 2)⁻¹,
so the left side is D - t * D', which is the claimed sum term by term.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05861.main := by
  intro l x t _ ht hD
  have hexp : ∀ τ : ℝ, OMA.S_arxiv_2002_05861.denominator x τ =
      ∑ s ∈ (univ : Finset (Fin (l + 1))).powerset, (∏ i ∈ s, -x i) * τ ^ s.card := by
    intro τ
    have h1 : OMA.S_arxiv_2002_05861.denominator x τ = ∏ i, (1 + (-x i * τ)) := by
      unfold OMA.S_arxiv_2002_05861.denominator
      refine prod_congr rfl (fun i _ => ?_)
      ring
    rw [h1, prod_one_add]
    refine sum_congr rfl (fun s _ => ?_)
    rw [prod_mul_distrib, prod_const]
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = ∑ s ∈ (univ : Finset (Fin (l + 1))).powerset,
      (∏ i ∈ s, -x i) * ((s.card : ℝ) * t ^ (s.card - 1)) := ⟨_, rfl⟩
  have hDd : HasDerivAt (OMA.S_arxiv_2002_05861.denominator x) D' t := by
    rw [funext hexp, hD']
    exact HasDerivAt.fun_sum (fun s _ => (hasDerivAt_pow s.card t).const_mul _)
  have hP0 := (hasDerivAt_neg t).fun_div hDd hD
  have hP : HasDerivAt (OMA.S_arxiv_2002_05861.parameter x)
      ((-1 * OMA.S_arxiv_2002_05861.denominator x t - -t * D') /
        OMA.S_arxiv_2002_05861.denominator x t ^ 2) t := hP0
  have hpt : OMA.S_arxiv_2002_05861.parameter x t =
      -t / OMA.S_arxiv_2002_05861.denominator x t := rfl
  have hsum : OMA.S_arxiv_2002_05861.denominator x t - t * D' =
      ∑ s ∈ (univ : Finset (Fin (l + 1))).powerset,
        (1 - (s.card : ℝ)) * ((∏ i ∈ s, -x i) * t ^ s.card) := by
    rw [hexp t, hD', mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun s _ => ?_)
    rcases Nat.eq_zero_or_pos s.card with h0 | hpos
    · rw [h0, Nat.cast_zero]
      ring
    · obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      push_cast
      ring
  rw [hP.deriv, hpt, ← hsum]
  generalize OMA.S_arxiv_2002_05861.denominator x t = D at hD ⊢
  rw [div_right_comm, neg_div, div_self ht, neg_div, neg_sq, one_div, inv_pow, inv_inv]
  linear_combination (D - t * D') * mul_inv_cancel₀ (pow_ne_zero 2 hD)
