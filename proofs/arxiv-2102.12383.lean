import OMAStatements.S_arxiv_2102_12383
import Mathlib

/-!
The Legendre symbol of the statement equals Mathlib's quadratic character (`quadraticChar_card_sqrts`).
Pick c with quadraticChar c = -1. Scaling all variables by c is a bijection of F^N, and by
homogeneity it multiplies P(α) by c^D, whose character is (-1)^D = -1. Hence the sum S equals -S.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_12383.main := by
  intro F _ _ _ hF N P D hP hD
  have hleg : ∀ a : F, OMA.S_arxiv_2102_12383.legendre F a = quadraticChar F a := by
    intro a
    have h := quadraticChar_card_sqrts hF a
    rw [Set.toFinset_ofPred] at h
    unfold OMA.S_arxiv_2102_12383.legendre
    rw [h]
    ring
  obtain ⟨c, hc⟩ := quadraticChar_exists_neg_one hF
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hom : ∀ α : Fin N → F,
      MvPolynomial.aeval (fun i => c * α i) P = c ^ D * MvPolynomial.aeval α P := by
    intro α
    rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 : D = ∑ i, d i := by
      rw [hP.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_pow]
    rw [h1]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  let e : (Fin N → F) ≃ (Fin N → F) :=
    { toFun := fun α i => c * α i
      invFun := fun α i => c⁻¹ * α i
      left_inv := fun α => funext fun i => inv_mul_cancel_left₀ hc0 (α i)
      right_inv := fun α => funext fun i => mul_inv_cancel_left₀ hc0 (α i) }
  have hS : OMA.S_arxiv_2102_12383.legendreSum F P = - OMA.S_arxiv_2102_12383.legendreSum F P := by
    unfold OMA.S_arxiv_2102_12383.legendreSum
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv e _ _ (fun α => ?_)
    simp only [e, Equiv.coe_fn_mk]
    rw [hleg, hleg, hom, map_mul, map_pow, hc, Odd.neg_one_pow hD]
    ring
  omega
