import OMAStatements.S_arxiv_2103_14106

namespace OMA.P_arxiv_2103_14106

open OMA.S_arxiv_2103_14106

private lemma hilbert_eq (K : Type) [Field K] (n d : ℕ) (hn : 0 < n) :
    hilbert K n d = (n + d - 1).choose d := by
  unfold hilbert
  -- Construct a basis of homogeneousSubmodule (Fin n) K d indexed by {m : Fin n →₀ ℕ // m.sum (fun _ k => k) = d}
  let ι := {m : Fin n →₀ ℕ // m.sum (fun _ k => k) = d}
  -- Equivalence between ι and Sym (Fin n) d!
  let e : ι ≃ Sym (Fin n) d :=
    { toFun := fun ⟨m, hm⟩ =>
        ⟨Multiset.ofList ((Finset.univ.toList).flatMap fun i => List.replicate (m i) i), by
          simp only [Multiset.coe_card, List.length_flatMap, List.length_replicate]
          have hsum : (Finset.univ.toList.map fun i => m i).sum = ∑ i : Fin n, m i := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
            rfl
          rw [hsum]
          simpa [Finsupp.sum_fintype] using hm⟩
      invFun := fun s =>
        ⟨Finsupp.onFinset Finset.univ (fun i => s.1.count i) (fun _ _ => Finset.mem_univ _), by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp only [Finsupp.onFinset_apply]
          have hcard := Multiset.toFinset_sum_count_eq s.1
          have hsub : s.1.toFinset ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub (fun x _ hx => Multiset.count_eq_zero.mpr (by simpa using hx)),
            hcard, s.2]⟩
      left_inv := fun ⟨m, hm⟩ => by
        ext i
        simp only [Finsupp.onFinset_apply, Multiset.coe_count, List.count_flatMap, Function.comp_def]
        have hsum : (Finset.univ.toList.map fun a => List.count i (List.replicate (m a) a)).sum =
            ∑ a : Fin n, List.count i (List.replicate (m a) a) := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hsum, Finset.sum_eq_single i]
        · simp [List.count_replicate]
        · intro b _ hbi
          rw [List.count_replicate, if_neg (by simp [hbi])]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      right_inv := fun s => by
        apply Subtype.ext
        ext i
        simp only [Multiset.coe_count, List.count_flatMap, Finsupp.onFinset_apply, Function.comp_def]
        have hsum : (Finset.univ.toList.map fun a => List.count i (List.replicate (s.1.count a) a)).sum =
            ∑ a : Fin n, List.count i (List.replicate (s.1.count a) a) := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hsum, Finset.sum_eq_single i]
        · simp [List.count_replicate]
        · intro b _ hbi
          rw [List.count_replicate, if_neg (by simp [hbi])]
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  let _ : Fintype ι := Fintype.ofEquiv (Sym (Fin n) d) e.symm
  -- Basis of homogeneousSubmodule (Fin n) K d indexed by ι
  let B : Module.Basis ι K (MvPolynomial.homogeneousSubmodule (Fin n) K d) :=
    Module.Basis.mk (v := fun m => ⟨MvPolynomial.monomial m.1 1, MvPolynomial.isHomogeneous_monomial _ m.2⟩)
      (by
        rw [linearIndependent_iff']
        intro s g hg i hi
        have hval : (∑ j ∈ s, g j • MvPolynomial.monomial j.1 (1 : K)) = 0 := by
          have := congrArg Subtype.val hg
          simpa [Submodule.coe_sum, Submodule.coe_smul] using this
        have hcoeff := congrArg (MvPolynomial.coeff i.1) hval
        rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single i] at hcoeff
        · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using hcoeff
        · intro j _ hji
          have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]
        · intro hi_not; exact absurd hi hi_not)
      (by
        rintro ⟨p, hp⟩ _
        rw [Submodule.mem_span_range_iff_exists_fun]
        have hsup : ∀ m : Fin n →₀ ℕ, MvPolynomial.coeff m p ≠ 0 → m.sum (fun _ k => k) = d := by
          intro m hm
          have h1 := hp hm
          simpa [Finsupp.weight_apply] using h1
        let f : ι → K := fun m => MvPolynomial.coeff m.1 p
        refine ⟨f, ?_⟩
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul]
        ext m
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m.sum (fun _ k => k) = d
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp [f, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
          · intro j _ hjm
            have hne : j.1 ≠ m := fun h => hjm (Subtype.ext h)
            simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [Finset.sum_eq_zero]
          · symm
            by_contra hne
            exact hm (hsup m hne)
          · intro j _
            have hne : j.1 ≠ m := fun h => hm (h ▸ j.2)
            simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne])
  rw [Module.finrank_eq_card_basis B, Fintype.card_congr e, Sym.card_sym_eq_multichoose,
    Fintype.card_fin, Nat.multichoose_eq]

theorem solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn hd
  refine ⟨hilbert_eq K n d hn, ?_⟩
  rw [hilbert_eq K n (d + 1) hn]
  congr 1
  omega

end OMA.P_arxiv_2103_14106

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main :=
  OMA.P_arxiv_2103_14106.solution
