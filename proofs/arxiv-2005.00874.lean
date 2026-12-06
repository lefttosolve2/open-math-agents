import OMAStatements.S_arxiv_2005_00874

namespace OMA.P_arxiv_2005_00874

open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- Two morphisms into a separated scheme from a reduced scheme that agree after
precomposition with a dominant morphism are equal. -/
private lemma eq_of_comp_isDominant {W Z X : Scheme} [X.IsSeparated] [IsReduced Z]
    (h : W ⟶ Z) [IsDominant h] (φ₁ φ₂ : Z ⟶ X) (hc : h ≫ φ₁ = h ≫ φ₂) : φ₁ = φ₂ := by
  let d : X ⟶ X ⨯ X := Limits.prod.lift (𝟙 X) (𝟙 X)
  let g : Z ⟶ X ⨯ X := Limits.prod.lift φ₁ φ₂
  let E := Limits.pullback g d
  let i : E ⟶ Z := Limits.pullback.fst g d
  have hd_closed : IsClosedImmersion d := inferInstance
  have hi_closed : IsClosedImmersion i :=
    IsClosedImmersion.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback g d).flip hd_closed
  have hcomp : h ≫ g = (h ≫ φ₁) ≫ d := by
    apply Limits.prod.hom_ext <;> simp [g, d, hc]
  let liftH : W ⟶ E := Limits.pullback.lift h (h ≫ φ₁) hcomp
  have hlift : liftH ≫ i = h := Limits.pullback.lift_fst _ _ _
  have hdom_comp : IsDominant (liftH ≫ i) := by rw [hlift]; infer_instance
  have hdom : IsDominant i := IsDominant.of_comp liftH i
  have hstdom : IsSchemeTheoreticallyDominant i :=
    IsSchemeTheoreticallyDominant.of_isDominant i
  have hker : Scheme.Hom.ker i = ⊥ := IsSchemeTheoreticallyDominant.ker_eq_bot i
  have hiso : IsIso i := (IsClosedImmersion.isIso_iff_ker_eq_bot).mpr hker
  have hi_eq : i ≫ φ₁ = i ≫ φ₂ := by
    have hcond := Limits.pullback.condition (f := g) (g := d)
    have h1 := congrArg (· ≫ Limits.prod.fst) hcond
    have h2 := congrArg (· ≫ Limits.prod.snd) hcond
    simp only [Category.assoc, g, d, Limits.prod.lift_fst, Limits.prod.lift_snd,
      Category.comp_id] at h1 h2
    exact h1.trans h2.symm
  exact (cancel_epi i).mp hi_eq

end OMA.P_arxiv_2005_00874

section
open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- Gluing the local inverses along the pullback overlap using separatedness of `X`,
irreducibility of `X` and `Y`, and reducedness of `Y` yields a global inverse to `f`. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_00874.main := by
  intro X Y _ _ _ _ f U V hU hV hUne e he
  let 𝒰Y := Y.openCoverOfIsOpenCover V hV
  let 𝒰X := X.openCoverOfIsOpenCover U hU
  let g₀ : ∀ i : 𝒰Y.I₀, 𝒰Y.X i ⟶ X := fun i => (e i).inv ≫ (U i).ι
  have hcompat : ∀ x y : 𝒰Y.I₀,
      Limits.pullback.fst (𝒰Y.f x) (𝒰Y.f y) ≫ g₀ x =
        Limits.pullback.snd (𝒰Y.f x) (𝒰Y.f y) ≫ g₀ y := by
    intro x y
    change Limits.pullback.fst (V x).ι (V y).ι ≫ (e x).inv ≫ (U x).ι =
      Limits.pullback.snd (V x).ι (V y).ι ≫ (e y).inv ≫ (U y).ι
    let P := Limits.pullback (V x).ι (V y).ι
    let p₁ : P ⟶ (V x).toScheme := Limits.pullback.fst (V x).ι (V y).ι
    let p₂ : P ⟶ (V y).toScheme := Limits.pullback.snd (V x).ι (V y).ι
    have hp₁ : IsOpenImmersion p₁ := inferInstance
    have hpY : IsOpenImmersion (p₁ ≫ (V x).ι) := IsOpenImmersion.comp p₁ (V x).ι
    have hP_red : IsReduced P :=
      instIsClosedUnderIsomorphismsSchemeIsReduced.of_iso
        ((p₁ ≫ (V x).ι).isoOpensRange.symm) inferInstance
    let U₀ : X.Opens := U x ⊓ U y
    let j₁ : U₀.toScheme ⟶ (U x).toScheme := X.homOfLE inf_le_left
    let j₂ : U₀.toScheme ⟶ (U y).toScheme := X.homOfLE inf_le_right
    have hj_eq : (j₁ ≫ (e x).hom) ≫ (V x).ι = (j₂ ≫ (e y).hom) ≫ (V y).ι := by
      rw [Category.assoc, Category.assoc, ← he x, ← he y,
        ← Category.assoc, ← Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    let h₀ : U₀.toScheme ⟶ P := Limits.pullback.lift (j₁ ≫ (e x).hom) (j₂ ≫ (e y).hom) hj_eq
    have hh₀_p₁ : h₀ ≫ p₁ = j₁ ≫ (e x).hom := Limits.pullback.lift_fst _ _ _
    have hh₀_p₂ : h₀ ≫ p₂ = j₂ ≫ (e y).hom := Limits.pullback.lift_snd _ _ _
    have hh₀_open : IsOpenImmersion h₀ := by
      have _ : IsOpenImmersion (h₀ ≫ p₁) := by
        rw [hh₀_p₁]
        exact IsOpenImmersion.comp j₁ (e x).hom
      exact IsOpenImmersion.of_comp h₀ p₁
    have hP_pre : PreirreducibleSpace P := by
      refine ⟨?_⟩
      intro s t hs ht hsn htn
      have hEmb := Scheme.Hom.isOpenEmbedding (p₁ ≫ (V x).ι)
      rw [Set.univ_inter] at hsn htn
      obtain ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ :=
        PreirreducibleSpace.isPreirreducible_univ (X := Y)
          (⇑(p₁ ≫ (V x).ι) '' s) (⇑(p₁ ≫ (V x).ι) '' t)
          (hEmb.isOpenMap _ hs) (hEmb.isOpenMap _ ht)
          (by simpa using hsn.image (⇑(p₁ ≫ (V x).ι)))
          (by simpa using htn.image (⇑(p₁ ≫ (V x).ι)))
      exact ⟨a, Set.mem_univ a, ha, hEmb.injective hab ▸ hb⟩
    have hU₀_ne : (U₀ : Set X).Nonempty := by
      obtain ⟨u, _, hu⟩ := PreirreducibleSpace.isPreirreducible_univ (X := X)
        (U x : Set X) (U y : Set X) (U x).isOpen (U y).isOpen
        (by simpa using hUne x) (by simpa using hUne y)
      exact ⟨u, hu⟩
    have h₀_ne : (Set.range (h₀ : U₀.toScheme ⟶ P)).Nonempty := by
      obtain ⟨u, hu⟩ := hU₀_ne
      exact ⟨h₀ ⟨u, hu⟩, Set.mem_range_self _⟩
    have h₀_dense : DenseRange (h₀ : U₀.toScheme ⟶ P) := by
      rw [DenseRange, dense_iff_inter_open]
      intro t ht htn
      obtain ⟨p, _, hp⟩ := hP_pre.isPreirreducible_univ (Set.range (h₀ : U₀.toScheme ⟶ P)) t
        (Scheme.Hom.isOpenEmbedding h₀).isOpen_range ht
        (by simpa using h₀_ne) (by simpa using htn)
      exact ⟨p, hp.2, hp.1⟩
    have h₀_dom : IsDominant h₀ := IsDominant.mk h₀_dense
    have hc : h₀ ≫ (p₁ ≫ (e x).inv ≫ (U x).ι) = h₀ ≫ (p₂ ≫ (e y).inv ≫ (U y).ι) := by
      rw [← Category.assoc, hh₀_p₁, Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι,
        ← Category.assoc, hh₀_p₂, Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
    exact @OMA.P_arxiv_2005_00874.eq_of_comp_isDominant _ _ _ _ hP_red h₀ h₀_dom _ _ hc
  let g : Y ⟶ X := 𝒰Y.glueMorphisms g₀ hcompat
  have hgf : g ≫ f = 𝟙 Y := by
    apply 𝒰Y.hom_ext
    intro i
    rw [← Category.assoc, 𝒰Y.ι_glueMorphisms, Category.comp_id]
    change ((e i).inv ≫ (U i).ι) ≫ f = (V i).ι
    rw [Category.assoc, he i, Iso.inv_hom_id_assoc]
  have hfg : f ≫ g = 𝟙 X := by
    apply 𝒰X.hom_ext
    intro i
    change (U i).ι ≫ f ≫ g = (U i).ι ≫ 𝟙 X
    rw [← Category.assoc, he i, Category.assoc, Category.comp_id]
    have hι : (V i).ι ≫ g = g₀ i := 𝒰Y.ι_glueMorphisms g₀ hcompat i
    rw [hι]
    change (e i).hom ≫ (e i).inv ≫ (U i).ι = (U i).ι
    rw [Iso.hom_inv_id_assoc]
  exact ⟨⟨g, hfg, hgf⟩⟩

end
