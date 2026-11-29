import OMAStatements.S_arxiv_2308_01821

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_01821.main := by
  intro n G H _ _ hdeg hne
  by_contra hw
  apply hne
  have sub : ∀ G H : OMA.S_arxiv_2308_01821.Digraph n,
      (∀ i, OMA.S_arxiv_2308_01821.childrenIn G i Finset.univ = OMA.S_arxiv_2308_01821.childrenIn H i Finset.univ) →
      ¬ OMA.S_arxiv_2308_01821.witness G H →
      ∀ i j, H.arc i j = true → j ∈ OMA.S_arxiv_2308_01821.neighbors G i := by
    intro G H hd hw i j hij
    by_contra hj
    apply hw
    refine ⟨i, OMA.S_arxiv_2308_01821.neighbors G i, subset_rfl, fun _ _ u hu _ => hu, ?_⟩
    have e : OMA.S_arxiv_2308_01821.childrenIn G i (OMA.S_arxiv_2308_01821.neighbors G i)
        = OMA.S_arxiv_2308_01821.childrenIn G i Finset.univ := by
      unfold OMA.S_arxiv_2308_01821.childrenIn
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      cases h : G.arc i x
      · rfl
      · exact absurd (by simp [OMA.S_arxiv_2308_01821.neighbors, h]) hx
    rw [e, hd i]
    unfold OMA.S_arxiv_2308_01821.childrenIn
    apply Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ j) hj
    · simp [hij]
    · intros; exact Nat.zero_le _
  have h1 := sub G H hdeg (fun h => hw (Or.inl h))
  have h2 := sub H G (fun i => (hdeg i).symm) (fun h => hw (Or.inr h))
  have skel : ∀ i j, (G.arc i j).toNat + (G.arc j i).toNat = (H.arc i j).toNat + (H.arc j i).toNat := by
    intro i j
    have a := h1 i j
    have b := h2 i j
    have c := h1 j i
    have d := h2 j i
    have e := G.asymm i j
    have f := H.asymm i j
    simp [OMA.S_arxiv_2308_01821.neighbors] at a b c d
    revert a b c d e f
    cases G.arc i j <;> cases G.arc j i <;> cases H.arc i j <;> cases H.arc j i <;> simp
  have key : ∀ G H : OMA.S_arxiv_2308_01821.Digraph n,
      (∀ i, OMA.S_arxiv_2308_01821.childrenIn G i Finset.univ = OMA.S_arxiv_2308_01821.childrenIn H i Finset.univ) →
      (∀ i j, (G.arc i j).toNat + (G.arc j i).toNat = (H.arc i j).toNat + (H.arc j i).toNat) →
      ∀ u v, Relation.ReflTransGen (fun u v => G.arc u v = true) u v →
        Relation.ReflTransGen (fun u v => H.arc u v = true) u v := by
    intro G H hd sk u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      by_contra hc
      classical
      let S := Finset.univ.filter (fun x => Relation.ReflTransGen (fun u v => H.arc u v = true) b x)
      have hbS : b ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hcS : c ∉ S := fun h => hc (Finset.mem_filter.1 h).2
      have split : ∀ K : OMA.S_arxiv_2308_01821.Digraph n,
          ∑ i ∈ S, OMA.S_arxiv_2308_01821.childrenIn K i Finset.univ
            = (∑ i ∈ S, ∑ j ∈ S, (K.arc i j).toNat) + ∑ i ∈ S, ∑ j ∈ Sᶜ, (K.arc i j).toNat := by
        intro K
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_add_sum_compl]
        rfl
      have dbl : ∀ K : OMA.S_arxiv_2308_01821.Digraph n,
          ∑ i ∈ S, ∑ j ∈ S, ((K.arc i j).toNat + (K.arc j i).toNat)
            = 2 * ∑ i ∈ S, ∑ j ∈ S, (K.arc i j).toNat := by
        intro K
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => (K.arc j i).toNat), two_mul]
      have inner : ∑ i ∈ S, ∑ j ∈ S, (G.arc i j).toNat = ∑ i ∈ S, ∑ j ∈ S, (H.arc i j).toNat := by
        have : ∑ i ∈ S, ∑ j ∈ S, ((G.arc i j).toNat + (G.arc j i).toNat)
            = ∑ i ∈ S, ∑ j ∈ S, ((H.arc i j).toNat + (H.arc j i).toNat) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => sk i j))
        rw [dbl, dbl] at this
        omega
      have out : ∑ i ∈ S, ∑ j ∈ Sᶜ, (H.arc i j).toNat = 0 := by
        refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => ?_))
        cases h : H.arc i j
        · rfl
        · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.tail h⟩)
            (Finset.mem_compl.1 hj)
      have tot : ∑ i ∈ S, OMA.S_arxiv_2308_01821.childrenIn G i Finset.univ
          = ∑ i ∈ S, OMA.S_arxiv_2308_01821.childrenIn H i Finset.univ :=
        Finset.sum_congr rfl (fun i _ => hd i)
      rw [split, split, inner, out] at tot
      have z : ∑ i ∈ S, ∑ j ∈ Sᶜ, (G.arc i j).toNat = 0 := by omega
      have z1 := Finset.sum_eq_zero_iff.1 z b hbS
      have z2 := Finset.sum_eq_zero_iff.1 z1 c (Finset.mem_compl.2 hcS)
      rw [hbc] at z2
      simp at z2
  intro i j
  have f := key G H hdeg skel
  have g := key H G (fun i => (hdeg i).symm) (fun i j => (skel i j).symm)
  exact ⟨fun h => ⟨f _ _ h.1, f _ _ h.2⟩, fun h => ⟨g _ _ h.1, g _ _ h.2⟩⟩
