import OMAStatements.S_arxiv_2103_14106

namespace OMA.S_arxiv_2103_14106

private lemma hilbert_eq (K : Type) [Field K] (n d : ℕ) (hn : 0 < n) :
    hilbert K n d = (n + d - 1).choose d := by
  unfold hilbert
  have hdeg : ∀ s : Sym (Fin n) d, s.val.toFinsupp.degree = d := fun s => by
    have h1 := Finsupp.card_toMultiset s.val.toFinsupp
    rw [Multiset.toFinsupp_toMultiset] at h1
    exact h1.symm.trans s.prop
  let e : MvPolynomial.homogeneousSubmodule (Fin n) K d ≃ₗ[K] (Sym (Fin n) d → K) :=
    { toFun := fun p s => MvPolynomial.coeff s.val.toFinsupp p.1
      map_add' := fun p q => by ext s; simp
      map_smul' := fun c p => by ext s; simp
      invFun := fun c =>
        ⟨∑ s : Sym (Fin n) d, MvPolynomial.monomial s.val.toFinsupp (c s), by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin n) K d) fun s _ => ?_
          rw [MvPolynomial.mem_homogeneousSubmodule]
          exact MvPolynomial.isHomogeneous_monomial (c s) (hdeg s)⟩
      left_inv := fun p => by
        apply Subtype.ext
        change ∑ s : Sym (Fin n) d, MvPolynomial.monomial s.val.toFinsupp
            (MvPolynomial.coeff s.val.toFinsupp p.1) = p.1
        ext m
        rw [MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        by_cases hm : m.degree = d
        · let s0 : Sym (Fin n) d := ⟨m.toMultiset, by
            rw [Finsupp.card_toMultiset]
            exact hm⟩
          have hs0 : s0.val.toFinsupp = m := Finsupp.toMultiset_toFinsupp m
          rw [Finset.sum_eq_single s0]
          · rw [if_pos hs0, hs0]
          · intro s _ hs
            rw [if_neg]
            intro heq
            apply hs
            apply Subtype.ext
            exact Multiset.toFinsupp.injective (heq.trans hs0.symm)
          · intro hmem; exact absurd (Finset.mem_univ s0) hmem
        · rw [Finset.sum_eq_zero]
          · symm
            by_contra hne
            have hp : p.1.IsHomogeneous d := p.2
            have h1 := hp hne
            simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at h1
            exact hm h1
          · intro s _
            rw [if_neg]
            intro heq
            exact hm (heq ▸ hdeg s)
      right_inv := fun c => by
        ext s
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ ht
          rw [if_neg]
          intro heq
          exact ht (Subtype.ext (Multiset.toFinsupp.injective heq))
        · intro hmem; exact absurd (Finset.mem_univ s) hmem }
  rw [e.finrank_eq, Module.finrank_pi, Sym.card_sym_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq]

private lemma w_main : ∀ (K : Type) [Field K] (n d : ℕ), 0 < n → 0 < d →
    hilbert K n d = (n + d - 1).choose d ∧
    hilbert K n (d + 1) = ((n + d - 1) + 1).choose (d + 1) := by
  intro K _ n d hn _
  refine ⟨hilbert_eq K n d hn, ?_⟩
  rw [hilbert_eq K n (d + 1) hn]
  congr 1
  omega

end OMA.S_arxiv_2103_14106

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := OMA.S_arxiv_2103_14106.w_main
