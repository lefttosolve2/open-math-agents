import OMAStatements.S_mo_409036

open scoped BigOperators

private lemma prod_monomial_single {G : Type*} [AddCommGroup G] (S : Finset G) :
    ∏ x ∈ S, Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ)) =
      Polynomial.monomial S.card (AddMonoidAlgebra.single (∑ x ∈ S, x) (1 : ℕ)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Finset.sum_empty, Polynomial.monomial_zero_left]
    rw [← AddMonoidAlgebra.one_def, map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Polynomial.monomial_mul_monomial,
      AddMonoidAlgebra.single_mul_single, one_mul, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, add_comm 1 s.card]

theorem OMA.solution : type_of% @OMA.S_mo_409036.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ k
    classical
    let P : Finset (Finset G) := (Finset.univ : Finset G).powersetCard k
    have hgen : OMA.S_mo_409036.generating (G := G) =
        ∑ S ∈ (Finset.univ : Finset G).powerset,
          Polynomial.monomial S.card (AddMonoidAlgebra.single (∑ x ∈ S, x) (1 : ℕ)) := by
      unfold OMA.S_mo_409036.generating
      simp_rw [add_comm (1 : Polynomial (AddMonoidAlgebra ℕ G))]
      rw [Finset.prod_add (g := fun _ : G => (1 : Polynomial (AddMonoidAlgebra ℕ G)))]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_const_one, mul_one]
      exact prod_monomial_single S
    have hcoeff : (OMA.S_mo_409036.generating (G := G)).coeff k =
        ∑ S ∈ P, AddMonoidAlgebra.single (∑ x ∈ S, x) (1 : ℕ) := by
      rw [hgen, Polynomial.finset_sum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S
      simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, eq_comm]
    have hcube : ((OMA.S_mo_409036.generating (G := G)).coeff k) ^ 3 =
        ∑ S₁ ∈ P, ∑ S₂ ∈ P, ∑ S₃ ∈ P,
          AddMonoidAlgebra.single ((∑ x ∈ S₁, x) + (∑ x ∈ S₂, x) + (∑ x ∈ S₃, x)) (1 : ℕ) := by
      rw [hcoeff, pow_three, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₃ _ => ?_
      rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        one_mul, one_mul]
    have hrhs : (((OMA.S_mo_409036.generating (G := G)).coeff k) ^ 3).coeff 0 =
        ((P ×ˢ (P ×ˢ P)).filter fun p => OMA.S_mo_409036.total p = 0).card := by
      rw [hcube]
      simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
        Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun S₁ _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun S₂ _ => Finset.sum_congr rfl fun S₃ _ => ?_
      simp only [OMA.S_mo_409036.total]
      by_cases h0 : (∑ x ∈ S₁, x) + (∑ x ∈ S₂, x) + (∑ x ∈ S₃, x) = 0
      · simp [h0]
      · simp [h0, Ne.symm h0]
    rw [hrhs, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun p => ⟨p.1, by
          simp only [Finset.mem_filter, Finset.mem_product, P, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          exact ⟨⟨p.2.1, p.2.2.1, p.2.2.2.1⟩, p.2.2.2.2⟩⟩
        invFun := fun p => ⟨p.1, by
          have hp := p.2
          simp only [Finset.mem_filter, Finset.mem_product, P, Finset.mem_powersetCard,
            Finset.subset_univ, true_and] at hp
          exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hp.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · intro G _ _ k
    classical
    split_ifs with hk
    · subst hk
      haveI : Unique (OMA.S_mo_409036.Triples G 0) :=
        { default := ⟨(∅, ∅, ∅), by simp [OMA.S_mo_409036.total]⟩
          uniq := fun ⟨⟨A, B, C⟩, hA, hB, hC, _⟩ => by
            apply Subtype.ext
            have hA0 : A = ∅ := Finset.card_eq_zero.mp hA
            have hB0 : B = ∅ := Finset.card_eq_zero.mp hB
            have hC0 : C = ∅ := Finset.card_eq_zero.mp hC
            subst hA0; subst hB0; subst hC0; rfl }
      exact Cardinal.mk_eq_one _
    · apply le_antisymm
      · have hinj : Function.Injective
            (Subtype.val : OMA.S_mo_409036.Triples G k → Finset G × Finset G × Finset G) :=
          Subtype.val_injective
        calc Cardinal.mk (OMA.S_mo_409036.Triples G k)
            ≤ Cardinal.mk (Finset G × Finset G × Finset G) := Cardinal.mk_le_of_injective hinj
          _ = Cardinal.mk (Finset G) * (Cardinal.mk (Finset G) * Cardinal.mk (Finset G)) := by
              simp [Cardinal.mk_prod, Cardinal.lift_id]
          _ = Cardinal.mk G * (Cardinal.mk G * Cardinal.mk G) := by
              rw [Cardinal.mk_finset_of_infinite]
          _ = Cardinal.mk G := by
              rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G),
                Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)]
      · obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq G (k - 1)
        obtain ⟨h, hhA⟩ := Infinite.exists_notMem_finset A
        let s : G := ∑ x ∈ A, x
        let Bad : Finset G := A ∪ A.image (fun a => -a - h - 3 • s)
        let f : {g : G // g ∉ Bad} → OMA.S_mo_409036.Triples G k := fun g =>
          ⟨(insert g.1 A, insert (-g.1 - h - 3 • s) A, insert h A), by
            have hgA : g.1 ∉ A := fun hmem => g.2 (Finset.mem_union_left _ hmem)
            have hg2A : -g.1 - h - 3 • s ∉ A := by
              intro hmem
              apply g.2
              apply Finset.mem_union_right
              rw [Finset.mem_image]
              refine ⟨-g.1 - h - 3 • s, hmem, ?_⟩
              abel
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hgA, hA]; omega
            · rw [Finset.card_insert_of_notMem hg2A, hA]; omega
            · rw [Finset.card_insert_of_notMem hhA, hA]; omega
            · simp only [OMA.S_mo_409036.total, Finset.sum_insert hgA,
                Finset.sum_insert hg2A, Finset.sum_insert hhA]
              change (g.1 + s) + (-g.1 - h - 3 • s + s) + (h + s) = 0
              abel⟩
        have hfinj : Function.Injective f := by
          intro g₁ g₂ heq
          have h1 : insert g₁.1 A = insert g₂.1 A := congrArg (fun p => p.1.1) heq
          have hg₁A : g₁.1 ∉ A := fun hmem => g₁.2 (Finset.mem_union_left _ hmem)
          have hmem : g₁.1 ∈ insert g₂.1 A := h1 ▸ Finset.mem_insert_self g₁.1 A
          rcases Finset.mem_insert.mp hmem with hEq | hInA
          · exact Subtype.ext hEq
          · exact absurd hInA hg₁A
        have hcompl_card : Cardinal.mk {g : G // g ∉ Bad} = Cardinal.mk G := by
          have hadd : Cardinal.mk {g : G // g ∈ Bad} + Cardinal.mk {g : G // g ∉ Bad} =
              Cardinal.mk G := by
            rw [← Cardinal.mk_sum_compl (Bad : Set G)]
            rfl
          have hfin : Cardinal.mk {g : G // g ∈ Bad} < Cardinal.aleph0 := by
            exact Cardinal.lt_aleph0_of_finite _
          have hinf : Cardinal.aleph0 ≤ Cardinal.mk {g : G // g ∉ Bad} := by
            have hinf_compl : (Bad : Set G)ᶜ.Infinite := by
              rw [Set.compl_eq_univ_diff]
              exact Set.infinite_univ.diff Bad.finite_toSet
            haveI : Infinite {g : G // g ∉ Bad} := hinf_compl.to_subtype
            exact Cardinal.aleph0_le_mk _
          rw [Cardinal.add_eq_right hinf (le_of_lt (lt_of_lt_of_le hfin hinf))] at hadd
          exact hadd
        calc Cardinal.mk G = Cardinal.mk {g : G // g ∉ Bad} := hcompl_card.symm
          _ ≤ Cardinal.mk (OMA.S_mo_409036.Triples G k) := Cardinal.mk_le_of_injective hfinj
