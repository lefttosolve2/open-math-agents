import OMAStatements.S_arxiv_2102_12383

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_12383.main := by
  intro F _ _ _ hF N P D hP hD
  have hleg : ∀ a : F, OMA.S_arxiv_2102_12383.legendre F a = quadraticChar F a := by
    intro a
    have h := quadraticChar_card_sqrts hF a
    unfold OMA.S_arxiv_2102_12383.legendre
    have e : ((univ.filter fun x : F => x ^ 2 = a).card : ℤ) =
        ({x : F | x ^ 2 = a}.toFinset.card : ℤ) := by
      congr 2; ext x; simp
    rw [e, h]; ring
  have hscale : ∀ (x : F) (α : Fin N → F),
      MvPolynomial.aeval (x • α) P = x ^ D * MvPolynomial.aeval α P := by
    intro x α
    simp only [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hd)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rw [show ∑ i ∈ d.support, d i = D by
      rw [← hdeg, Finsupp.weight_apply, Finsupp.sum]; simp]
    ring
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hF
  have hx0 : x ≠ 0 := by rintro rfl; exact hx ⟨0, (mul_zero 0).symm⟩
  have hχ : quadraticChar F x = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hx
  have key : OMA.S_arxiv_2102_12383.legendreSum F P =
      - OMA.S_arxiv_2102_12383.legendreSum F P := by
    unfold OMA.S_arxiv_2102_12383.legendreSum
    let e : (Fin N → F) ≃ (Fin N → F) :=
      { toFun := fun α => x • α, invFun := fun α => x⁻¹ • α,
        left_inv := fun α => by simp [smul_smul, inv_mul_cancel₀ hx0],
        right_inv := fun α => by simp [smul_smul, mul_inv_cancel₀ hx0] }
    conv_lhs => rw [← e.sum_comp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [e, Equiv.coe_fn_mk, hleg, hscale, map_mul, map_pow, hχ, hD.neg_one_pow]
    ring
  omega
