import OMAStatements.S_mo_417449

namespace OMA.S_mo_417449_Proof

private lemma main_proof :
    ∀ (A : Type*) [CommRing A] [IsLocalRing A],
      IsNoetherianRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) →
        (IsNoetherianRing A ↔
          ∀ J : Ideal A, J.FG → IsHausdorff (IsLocalRing.maximalIdeal A) (A ⧸ J)) := by
  intro A _ _ hNoethHat
  let m : Ideal A := IsLocalRing.maximalIdeal A
  constructor
  · intro hNoethA J _
    rw [isHausdorff_iff]
    intro x hx
    have hsub : x ∈ (⨅ n : ℕ, m ^ n • (⊤ : Submodule A (A ⧸ J))) := by
      rw [Submodule.mem_iInf]
      intro n
      have hn := hx n
      rw [SModEq.sub_mem, sub_zero] at hn
      exact hn
    have hbot : (⨅ n : ℕ, m ^ n • (⊤ : Submodule A (A ⧸ J))) = ⊥ :=
      Ideal.iInf_pow_smul_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    rw [hbot, Submodule.mem_bot] at hsub
    exact hsub
  · intro hHaus
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    let ι : A →+* AdicCompletion m A := algebraMap A (AdicCompletion m A)
    have hfg_map : (I.map ι).FG := IsNoetherian.noetherian (I.map ι)
    obtain ⟨T, hT⟩ := hfg_map
    have hT_mem : ∀ t ∈ T, t ∈ Ideal.span (ι '' (I : Set A)) := by
      intro t ht
      have ht' : t ∈ I.map ι := by rw [← hT]; exact Ideal.subset_span ht
      simpa [Ideal.map] using ht'
    have hfin_supp : ∀ t : T, ∃ s : Finset A, (↑s : Set A) ⊆ (I : Set A) ∧
        t.1 ∈ Ideal.span (ι '' (s : Set A)) := by
      intro t
      have ht := hT_mem t.1 t.2
      rw [Submodule.mem_span_iff_exists_finset_subset] at ht
      rcases ht with ⟨f, sf, hsf, _, hsum⟩
      have hpre : ∀ u : sf, ∃ a ∈ I, ι a = u.1 := fun u => hsf u.2
      classical
      let s : Finset A := sf.attach.image (fun u => (hpre u).choose)
      refine ⟨s, ?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, s] at ha
        rcases ha with ⟨u, hu, rfl⟩
        exact (hpre ⟨u, hu⟩).choose_spec.1
      · rw [← hsum]
        refine Ideal.sum_mem _ fun u hu => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
        refine ⟨(hpre ⟨u, hu⟩).choose, ?_, (hpre ⟨u, hu⟩).choose_spec.2⟩
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, s]
        exact ⟨u, hu, rfl⟩
    classical
    let S : Finset A := T.attach.biUnion (fun t => (hfin_supp t).choose)
    let J : Ideal A := Ideal.span (S : Set A)
    have hJS : J ≤ I := by
      rw [Ideal.span_le]
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, S] at ha
      rcases ha with ⟨t, ht, has⟩
      exact (hfin_supp ⟨t, ht⟩).choose_spec.1 has
    have hJfg : J.FG := ⟨S, rfl⟩
    have hJmap : I.map ι ≤ J.map ι := by
      rw [← hT, Ideal.span_le]
      intro t ht
      have h1 := (hfin_supp ⟨t, ht⟩).choose_spec.2
      have h2 : (hfin_supp ⟨t, ht⟩).choose ⊆ S := by
        intro a ha
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, S]
        exact ⟨t, ht, ha⟩
      have h3 : Ideal.span (ι '' ((hfin_supp ⟨t, ht⟩).choose : Set A)) ≤ Ideal.span (ι '' (S : Set A)) :=
        Ideal.span_mono (Set.image_mono (by exact_mod_cast h2))
      have h4 : Ideal.span (ι '' (S : Set A)) = J.map ι := by
        simp [J, Ideal.map_span]
      rw [← h4]
      exact h3 h1
    have hIJ : I = J := by
      apply le_antisymm _ hJS
      intro x hx
      have hx_map : ι x ∈ J.map ι := hJmap (Ideal.mem_map_of_mem ι hx)
      have hq : Ideal.Quotient.mk J x = 0 := by
        have hH := hHaus J hJfg
        rw [isHausdorff_iff] at hH
        apply hH
        intro n
        rw [SModEq.sub_mem, sub_zero]
        -- Apply evalₐ n : AdicCompletion m A →ₐ[A] A ⧸ m ^ n
        let π : AdicCompletion m A →+* A ⧸ m ^ n := (AdicCompletion.evalₐ m n).toRingHom
        have hπ_ι : ∀ a : A, π (ι a) = Ideal.Quotient.mk (m ^ n) a := by
          intro a
          exact AlgHom.commutes (AdicCompletion.evalₐ m n) a
        have hx_π : π (ι x) ∈ J.map (Ideal.Quotient.mk (m ^ n)) := by
          have hmem : π (ι x) ∈ (J.map ι).map π := Ideal.mem_map_of_mem π hx_map
          rw [Ideal.map_map] at hmem
          have hcomp : π.comp ι = Ideal.Quotient.mk (m ^ n) := by
            ext a
            exact hπ_ι a
          rwa [hcomp] at hmem
        rw [hπ_ι x] at hx_π
        have hker : x ∈ J ⊔ m ^ n := by
          have hmem : Ideal.Quotient.mk (m ^ n) x ∈ (J ⊔ m ^ n).map (Ideal.Quotient.mk (m ^ n)) := by
            exact Ideal.map_mono le_sup_left hx_π
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
          rcases hmem with ⟨y, hy, hyx⟩
          have hdiff : x - y ∈ m ^ n := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hyx, sub_self]
          have hxy : x = y + (x - y) := by ring
          rw [hxy]
          exact Submodule.add_mem _ hy (Ideal.mem_sup_right hdiff)
        rw [Submodule.mem_sup] at hker
        rcases hker with ⟨j, hj, r, hr, rfl⟩
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
        have hr1 : Ideal.Quotient.mk J r = r • (1 : A ⧸ J) := by
          rw [Algebra.smul_def, mul_one]; rfl
        rw [hr1]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq
    rw [hIJ]
    exact hJfg

end OMA.S_mo_417449_Proof

theorem OMA.solution : type_of% @OMA.S_mo_417449.main :=
  OMA.S_mo_417449_Proof.main_proof
