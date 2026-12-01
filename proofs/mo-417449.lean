import OMAStatements.S_mo_417449

private lemma mem_of_mem_map_adicCompletion {A : Type*} [CommRing A] (I J : Ideal A)
    (hH : IsHausdorff I (A ⧸ J)) {a : A}
    (ha : algebraMap A (AdicCompletion I A) a ∈ Ideal.map (algebraMap A (AdicCompletion I A)) J) :
    a ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hH.haus' (Ideal.Quotient.mk J a)
  intro n
  rw [SModEq.zero]
  have hmem_add : a ∈ J ⊔ I ^ n := by
    have heval_map : ∀ x ∈ Ideal.map (algebraMap A (AdicCompletion I A)) J,
        ∃ j ∈ J, AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) j := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, hj, by simp⟩
      · exact ⟨0, J.zero_mem, by simp⟩
      · rintro _ _ _ _ ⟨j₁, hj₁, h1⟩ ⟨j₂, hj₂, h2⟩
        exact ⟨j₁ + j₂, J.add_mem hj₁ hj₂, by rw [map_add, h1, h2, map_add]⟩
      · rintro c _ _ ⟨j, hj, h1⟩
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n c)
        refine ⟨b * j, J.mul_mem_left b hj, ?_⟩
        rw [smul_eq_mul, map_mul, ← hb, h1, map_mul]
    obtain ⟨j, hj, hjeq⟩ := heval_map _ ha
    have hsub : a - j ∈ I ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      have hae : Ideal.Quotient.mk (I ^ n) a = AdicCompletion.evalₐ I n (algebraMap A (AdicCompletion I A) a) := by
        simp
      rw [hae, hjeq, sub_self]
    have ha_eq : a = j + (a - j) := by ring
    rw [ha_eq]
    exact Submodule.add_mem_sup hj hsub
  rw [Submodule.mem_sup] at hmem_add
  obtain ⟨j, hj, y, hy, rfl⟩ := hmem_add
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
  have hy_smul : Ideal.Quotient.mk J y ∈ (I ^ n) • (⊤ : Submodule A (A ⧸ J)) := by
    have : Ideal.Quotient.mk J y = y • (1 : A ⧸ J) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul hy Submodule.mem_top
  exact hy_smul

theorem OMA.solution : type_of% @OMA.S_mo_417449.main := by
  intro A _ _ hNoethHat
  let m := IsLocalRing.maximalIdeal A
  constructor
  · intro hNoeth J _
    exact inferInstance
  · intro hClosed
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    let φ := algebraMap A (AdicCompletion m A)
    have hIhat_fg : (Ideal.map φ I).FG := IsNoetherian.noetherian (Ideal.map φ I)
    obtain ⟨S, hS⟩ := hIhat_fg
    have hmem_span : ∀ s ∈ S, ∃ F : Finset A, (↑F : Set A) ⊆ (I : Set A) ∧
        s ∈ Ideal.map φ (Ideal.span (F : Set A)) := by
      intro s hs
      have hsI : s ∈ Ideal.map φ I := by rw [← hS]; exact Ideal.subset_span hs
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hsI
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨{a}, by simpa using ha, Ideal.mem_map_of_mem φ (Ideal.subset_span (by simp))⟩
      · exact ⟨∅, by simp, Submodule.zero_mem _⟩
      · rintro _ _ _ _ ⟨F₁, hF₁, h1⟩ ⟨F₂, hF₂, h2⟩
        classical
        refine ⟨F₁ ∪ F₂, by simp [Set.union_subset_iff, hF₁, hF₂], ?_⟩
        have h1' : _ ∈ Ideal.map φ (Ideal.span ((F₁ ∪ F₂ : Finset A) : Set A)) :=
          Ideal.map_mono (Ideal.span_mono (by simp)) h1
        have h2' : _ ∈ Ideal.map φ (Ideal.span ((F₁ ∪ F₂ : Finset A) : Set A)) :=
          Ideal.map_mono (Ideal.span_mono (by simp)) h2
        exact Submodule.add_mem _ h1' h2'
      · rintro c _ _ ⟨F, hF, h1⟩
        exact ⟨F, hF, Submodule.smul_mem _ c h1⟩
    classical
    choose F hFsub hFmem using hmem_span
    let U : Finset A := S.attach.biUnion (fun s => F s.1 s.2)
    have hU_sub : (U : Set A) ⊆ (I : Set A) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_biUnion] at ha
      obtain ⟨⟨s, hs⟩, _, haF⟩ := ha
      exact hFsub s hs haF
    let J : Ideal A := Ideal.span (U : Set A)
    have hJI : J ≤ I := Ideal.span_le.mpr hU_sub
    have hJ_fg : J.FG := ⟨U, rfl⟩
    have hmap_eq : Ideal.map φ I ≤ Ideal.map φ J := by
      rw [← hS, Ideal.span_le]
      intro s hs
      have hsub : (F s hs : Set A) ⊆ (U : Set A) := by
        intro a ha
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨⟨s, hs⟩, Finset.mem_attach S ⟨s, hs⟩, ha⟩
      exact Ideal.map_mono (Ideal.span_mono hsub) (hFmem s hs)
    have hIJ : I ≤ J := by
      intro a ha
      exact mem_of_mem_map_adicCompletion m J (hClosed J hJ_fg)
        (hmap_eq (Ideal.mem_map_of_mem φ ha))
    have heq : I = J := le_antisymm hIJ hJI
    rw [heq]
    exact hJ_fg
