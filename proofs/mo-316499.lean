import OMAStatements.S_mo_316499

open CategoryTheory OMA.S_mo_316499 groupCohomology

private theorem castUnit (u : ℤˣ) : ((u : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> decide

private noncomputable abbrev signSequence (G : Type) [Group G] (χ : G →* ℤˣ) :
    ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (X₁ := signRep χ) (X₂ := signRep χ)
    (X₃ := Rep.trivial ℤ G (ZMod 2))
    ((2 : ℕ) • 𝟙 (signRep χ))
    (Rep.ofHom ⟨(Int.castAddHom (ZMod 2)).toIntLinearMap, by
      intro g
      apply LinearMap.ext
      intro x
      change (((χ g : ℤ) * x : ℤ) : ZMod 2) = (x : ZMod 2)
      rw [Int.cast_mul, castUnit, one_mul]⟩)
    (by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      change ((2 * x : ℤ) : ZMod 2) = 0
      rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul])

private theorem exact_of_underlying {k G : Type} [CommRing k] [Group G]
    (S : ShortComplex (Rep.{0} k G))
    (h : ∀ x : S.X₂, S.g.hom x = 0 → ∃ y : S.X₁, S.f.hom y = x) :
    S.Exact := by
  apply (forget₂ (Rep.{0} k G) (ModuleCat.{0} k)).reflects_exact_of_faithful S
  exact (ShortComplex.moduleCat_exact_iff _).mpr h

private theorem signSequence_exact (G : Type) [Group G] (χ : G →* ℤˣ) :
    (signSequence G χ).ShortExact := by
  let S := signSequence G χ
  have hf : ∀ x : ℤ, S.f.hom x = 2 * x := fun _ => rfl
  have hg : ∀ x : ℤ, S.g.hom x = (x : ZMod 2) := fun _ => rfl
  refine
    { exact := ?_
      mono_f := (Rep.mono_iff_injective _).mpr ?_
      epi_g := (Rep.epi_iff_surjective _).mpr ?_ }
  · apply exact_of_underlying S
    intro x hx
    change S.g.hom (x : ℤ) = 0 at hx
    rw [hg, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, (hf y).trans hy.symm⟩
  · intro x y h
    change S.f.hom x = S.f.hom y at h
    rw [hf, hf] at h
    exact (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)
  · intro x
    exact ⟨(x.val : ℤ), by rw [hg, Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private theorem splitTwoTorsion {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module ℤ U] [Module ℤ W]
    (d : U →ₗ[ℤ] W) (hu : ∀ x : U, (2 : ℕ) • x = 0) :
    Nonempty (U ≃+ LinearMap.ker d × LinearMap.range d) := by
  let : Module (ZMod 2) U := AddCommGroup.zmodModule hu
  let : Module (ZMod 2) (LinearMap.range d) :=
    AddCommGroup.zmodModule (n := 2) (fun x => by
      obtain ⟨y, hy⟩ := x.2
      apply Subtype.ext
      change (2 : ℕ) • (x : W) = 0
      rw [← hy, ← map_nsmul, hu, map_zero])
  let f : U →ₗ[ZMod 2] LinearMap.range d :=
    { toFun := d.rangeRestrict
      map_add' := fun x y => map_add d.rangeRestrict x y
      map_smul' := fun c x => by
        change d.rangeRestrict (c • x) = c • d.rangeRestrict x
        have hc : c = 0 ∨ c = 1 := by
          change c = (0 : Fin 2) ∨ c = (1 : Fin 2)
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hc with rfl | rfl <;> simp only [zero_smul, one_smul, map_zero] }
  have hf : Function.Surjective f := by
    rintro ⟨_, y, rfl⟩
    exact ⟨y, rfl⟩
  obtain ⟨e⟩ := quotient_prod_linearEquiv f.ker
  let eq₁ := f.quotKerEquivRange.trans
    ((LinearEquiv.ofEq _ ⊤ (LinearMap.range_eq_top.mpr hf)).trans Submodule.topEquiv)
  let eq₂ : f.ker ≃+ d.ker :=
    { toFun := fun x => ⟨x.1, congrArg Subtype.val x.2⟩
      invFun := fun x => ⟨x.1, Subtype.ext x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eq₃ : U ≃ₗ[ZMod 2] f.ker × LinearMap.range d :=
    e.symm.trans ((eq₁.prodCongr (LinearEquiv.refl _ _)).trans (LinearEquiv.prodComm _ _ _))
  exact ⟨eq₃.toAddEquiv.trans (eq₂.prodCongr (AddEquiv.refl _))⟩

private noncomputable def quotientKerAddEquivRange {R M N : Type*}
    [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) : (M ⧸ f.ker) ≃+ f.range :=
  f.quotKerEquivRange.toAddEquiv

theorem OMA.solution : type_of% @OMA.S_mo_316499.main := by
  intro G _ χ n
  dsimp only
  let S := signSequence G χ
  have hS : S.ShortExact := signSequence_exact G χ
  let V := groupCohomology S.X₁ n
  let W := groupCohomology S.X₁ (n + 1)
  let U := groupCohomology S.X₃ n
  let a : V →ₗ[ℤ] V := ((groupCohomology.functor ℤ G n).map S.f).hom
  let a' : W →ₗ[ℤ] W := ((groupCohomology.functor ℤ G (n + 1)).map S.f).hom
  let b : V →ₗ[ℤ] U := ((groupCohomology.functor ℤ G n).map S.g).hom
  let d : U →ₗ[ℤ] W := (δ hS n (n + 1) rfl).hom
  have addFun (i : ℕ) : (groupCohomology.functor ℤ G i).Additive := by
    change ((cochainsFunctor ℤ G) ⋙ (HomologicalComplex.homologyFunctor _ _ i)).Additive
    infer_instance
  have twoMap (i : ℕ) :
      (groupCohomology.functor ℤ G i).map S.f =
        (2 : ℕ) • 𝟙 ((groupCohomology.functor ℤ G i).obj S.X₁) := by
    have := addFun i
    change (groupCohomology.functor ℤ G i).map ((2 : ℕ) • 𝟙 S.X₁) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have ha : a = LinearMap.id + LinearMap.id := by
    dsimp only [a]
    rw [twoMap]
    ext x
    simp only [two_nsmul, ModuleCat.hom_add, ModuleCat.hom_id, LinearMap.add_apply,
      LinearMap.id_apply]
    rfl
  have ha' : a' = LinearMap.id + LinearMap.id := by
    dsimp only [a']
    rw [twoMap]
    ext x
    simp only [two_nsmul, ModuleCat.hom_add, ModuleCat.hom_id, LinearMap.add_apply,
      LinearMap.id_apply]
    rfl
  have hu : ∀ x : U, (2 : ℕ) • x = 0 := by
    intro x
    have := addFun n
    have hz : (2 : ℕ) • 𝟙 S.X₃ = 0 := by
      apply Rep.hom_ext
      ext y
      change (2 : ℕ) • (y : ZMod 2) = 0
      rw [nsmul_eq_mul]
      change (2 : ZMod 2) * _ = 0
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    have he := congrArg ((groupCohomology.functor ℤ G n).map) hz
    have hh : (2 : ℕ) • 𝟙 ((groupCohomology.functor ℤ G n).obj S.X₃) = 0 := by
      simpa only [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] using he
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) x
  have ex₁ : LinearMap.range a = LinearMap.ker b :=
    (mapShortComplex₂_exact hS n).moduleCat_range_eq_ker
  have ex₂ : LinearMap.range b = LinearMap.ker d :=
    (mapShortComplex₃_exact hS rfl).moduleCat_range_eq_ker
  have ex₃ : LinearMap.range d = LinearMap.ker a' :=
    (mapShortComplex₁_exact hS rfl).moduleCat_range_eq_ker
  obtain ⟨e⟩ := splitTwoTorsion d hu
  have h₁ : Nonempty (LinearMap.ker d ≃+ LinearMap.range b) := by
    rw [ex₂]
    exact ⟨AddEquiv.refl _⟩
  obtain ⟨e₁⟩ := h₁
  have h₂ : Nonempty ((V ⧸ LinearMap.ker b) ≃+ V ⧸ LinearMap.range a) := by
    rw [ex₁]
    exact ⟨AddEquiv.refl _⟩
  obtain ⟨e₂⟩ := h₂
  let f₁ := e₁.trans ((quotientKerAddEquivRange b).symm.trans e₂)
  have h₃ : Nonempty (LinearMap.range d ≃+ LinearMap.ker a') := by
    rw [ex₃]
    exact ⟨AddEquiv.refl _⟩
  obtain ⟨f₂⟩ := h₃
  change Nonempty (U ≃+ (V ⧸ LinearMap.range _) × LinearMap.ker _)
  rw [← ha, ← ha']
  exact ⟨e.trans (f₁.prodCongr f₂)⟩
