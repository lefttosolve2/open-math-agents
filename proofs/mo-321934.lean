import OMAStatements.S_mo_321934

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_321934.main := by
  classical
  intro k _ _ X C D f _ c d _ _ hfinite hclosed
  let P := ↥(Set.range c ∩ Set.range d)
  have : Finite P := hfinite.to_subtype
  let pFintype : Fintype P := Fintype.ofFinite P
  let K := CommRingCat.of k
  let F : P → Scheme := fun _ => Spec K
  -- The reduced intersection is the disjoint union of its rational points.
  let Z : Scheme := ∐ F
  let p (x : P) : F x ⟶ X := pointOfClosedPoint f x.1 (hclosed x.1 x.2)
  let i : Z ⟶ X := Sigma.desc p
  have hi_comp (x : P) : Sigma.ι F x ≫ i = p x := Sigma.ι_desc p x
  let t : ∀ x : P, F x := fun _ => IsLocalRing.closedPoint k
  have hi_apply (x : P) (z : F x) : i (Sigma.ι F x z) = x.1 := by
    rw [← Scheme.Hom.comp_apply, hi_comp]
    exact pointOfClosedPoint_apply f x.1 (hclosed x.1 x.2) z
  have hi_range : Set.range i = Set.range c ∩ Set.range d := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨y, w⟩, rfl⟩ := (sigmaMk F).surjective z
      simp only [sigmaMk_mk, hi_apply]
      exact y.2
    · intro hx
      exact ⟨Sigma.ι F ⟨x, hx⟩ (t ⟨x, hx⟩), hi_apply ⟨x, hx⟩ _⟩
  have hi_embedding : Topology.IsClosedEmbedding i := by
    apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap i.continuous
    · intro a b hab
      obtain ⟨⟨x, w⟩, rfl⟩ := (sigmaMk F).surjective a
      obtain ⟨⟨y, z⟩, rfl⟩ := (sigmaMk F).surjective b
      simp only [sigmaMk_mk, hi_apply] at hab
      have hxy : x = y := Subtype.ext hab
      subst y
      rw [Subsingleton.elim w z]
    · intro s _
      have h : i '' s = ⋃ x : i '' s, ({x.1} : Set X) := by
        ext x
        simp
      rw [h]
      have : (i '' s).Finite := hfinite.subset (hi_range ▸ Set.image_subset_range i s)
      have := this.to_subtype
      exact isClosed_iUnion_of_finite
        (fun x => hclosed x.1 (hi_range ▸ Set.image_subset_range i s x.2))
  have hi_stalks : SurjectiveOnStalks i := by
    constructor
    intro z
    obtain ⟨⟨x, w⟩, rfl⟩ := (sigmaMk F).surjective z
    rw [sigmaMk_mk]
    have : IsClosedImmersion (p x) :=
      AlgebraicGeometry.isClosedImmersion_of_comp_eq_id f (p x) (pointOfClosedPoint_comp f _ _)
    have hsurj : Function.Surjective (((Sigma.ι F x ≫ i).stalkMap w)) := by
      rw [Scheme.Hom.stalkMap_congr_hom _ _ (hi_comp x)]
      exact ((p x).stalkMap_surjective w).comp (ConcreteCategory.bijective_of_isIso _).2
    rw [Scheme.Hom.stalkMap_comp] at hsurj
    intro a
    let j := (Sigma.ι F x).stalkMap w
    obtain ⟨b, hb⟩ := hsurj (j a)
    exact ⟨b, (ConcreteCategory.bijective_of_isIso j).1 hb⟩
  have : IsClosedImmersion i :=
    { toSurjectiveOnStalks := hi_stalks, isClosedEmbedding := hi_embedding }
  let s : Z ⟶ Spec (CommRingCat.of (P → k)) := sigmaSpec (fun _ : P => K)
  have hred : AlgebraicGeometry.IsReduced Z := by
    exact AlgebraicGeometry.isReduced_of_isOpenImmersion s
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine ⟨Z, i, inferInstance, hred, hi_range, ?_, ?_⟩
  · intro U
    have := IsLocallyNoetherian.component_noetherian U
    exact IsNoetherian.noetherian _
  · let sectionsAlgebra : Algebra k Γ(Z, ⊤) :=
      ((Scheme.ΓSpecIso K).inv ≫ (i ≫ f).appTop).hom.toAlgebra
    let a : k →+* (P → k) := algebraMap k (P → k)
    have hbase : i ≫ f = s ≫ Spec.map (CommRingCat.ofHom a) := by
      apply Sigma.hom_ext
      intro x
      have hσ : Sigma.ι F x ≫ s =
          Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : P => k) x)) :=
        ι_sigmaSpec (fun _ : P => K) x
      have heval : CommRingCat.ofHom a ≫
          CommRingCat.ofHom (Pi.evalRingHom (fun _ : P => k) x) = 𝟙 K := by
        ext r
        rfl
      rw [← Category.assoc, hi_comp, ← Category.assoc, hσ, ← Spec.map_comp, heval, Spec.map_id]
      exact pointOfClosedPoint_comp f _ _
    let e : Γ(Z, ⊤) ≃+* (P → k) :=
      (Scheme.Γ.mapIso (asIso s).op).symm.commRingCatIsoToRingEquiv.trans
        (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
    -- Under the comparison with the product ring, base scalars act diagonally.
    have hscalar (r : k) : e (algebraMap k Γ(Z, ⊤) r) = algebraMap k (P → k) r := by
      change (((Scheme.ΓSpecIso K).inv ≫ (i ≫ f).appTop) ≫
        (Scheme.Γ.mapIso (asIso s).op).inv ≫ (Scheme.ΓSpecIso _).hom) r = a r
      have hcancel : s.appTop ≫ (Scheme.Γ.mapIso (asIso s).op).inv = 𝟙 _ :=
        (Scheme.Γ.mapIso (asIso s).op).hom_inv_id
      rw [hbase, Scheme.Hom.comp_appTop]
      simp only [Category.assoc]
      erw [← Category.assoc s.appTop, hcancel, Category.id_comp, Scheme.ΓSpecIso_naturality]
      simp
    let e' : Γ(Z, ⊤) ≃ₐ[k] (P → k) := { e with commutes' := hscalar }
    change Module.finrank k Γ(Z, ⊤) = Nat.card P
    rw [e'.toLinearEquiv.finrank_eq, Nat.card_eq_fintype_card, Module.finrank_pi]
