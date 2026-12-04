import OMAStatements.S_mo_316499

namespace OMA.X_mo_316499
open OMA.S_mo_316499 CategoryTheory

variable {G : Type} [Group G] (χ : G →* ℤˣ)

instance (priority := 10000) repModZ (X : Rep.{0} ℤ G) : Module ℤ X := X.hV2

theorem chi_cast (g : G) : ((χ g : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or (χ g) with h | h <;> rw [h] <;> decide

noncomputable def redLin : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

noncomputable def red : signRep χ ⟶ Rep.trivial ℤ G (ZMod 2) :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap (signRep χ).ρ
    (Rep.trivial ℤ G (ZMod 2)).ρ redLin (by
    intro g v
    change ((((χ g : ℤ) • v : ℤ)) : ZMod 2) = ((v : ℤ) : ZMod 2)
    rw [smul_eq_mul, Int.cast_mul, chi_cast, one_mul]))

noncomputable def twoX : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (𝟙 (signRep χ) + 𝟙 (signRep χ)) (red χ) (by
    ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
    change (((v + v : ℤ)) : ZMod 2) = 0
    rw [← two_mul, Int.cast_mul]
    have : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [this, zero_mul])

theorem aux_even (x : ℤ) (hx : (x : ZMod 2) = 0) : ∃ m : ℤ, m + m = x := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  obtain ⟨m, hm⟩ := hx
  exact ⟨m, by rw [hm]; push_cast; ring⟩

theorem twoX_exact : (twoX χ).ShortExact where
  exact := (forget₂ (Rep ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx => by
      exact aux_even x hx
  mono_f := (Rep.mono_iff_injective _).2 fun a b h => by
    have h' : (show ℤ from a) + (show ℤ from a) = (show ℤ from b) + (show ℤ from b) := h
    show (show ℤ from a) = (show ℤ from b)
    omega
  epi_g := (Rep.epi_iff_surjective _).2 fun z => by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (show ZMod 2 from z)
    exact ⟨(n : ℤ), hn⟩


theorem alg {R V U W : Type} [CommRing R] [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
    [Module R V] [Module R U] [Module R W]
    (a : V →ₗ[R] U) (d : U →ₗ[R] W)
    (h1 : LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[R] V)) = LinearMap.ker a)
    (h2 : LinearMap.range a = LinearMap.ker d)
    (h3 : LinearMap.range d = LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[R] W)))
    (h4 : ∀ u : U, u + u = 0) :
    Nonempty (U ≃+ (V ⧸ LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[R] V))) ×
      LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[R] W))) := by
  let e1 := ((Submodule.quotEquivOfEq _ _ h1).trans a.quotKerEquivRange).toAddEquiv
  let e3 := (LinearEquiv.ofEq _ _ h3).toAddEquiv
  let : Module (ZMod 2) U := AddCommGroup.zmodModule (n := 2) (fun u => by rw [two_nsmul]; exact h4 u)
  let Sg : Submodule (ZMod 2) U := AddSubgroup.toZModSubmodule 2 (LinearMap.range a).toAddSubgroup
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Sg
  let eSC : (Sg × C) ≃ₗ[ZMod 2] U := Submodule.prodEquivOfIsCompl Sg C hC
  -- S ≃+ range a
  let eS : Sg ≃+ LinearMap.range a :=
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun r => ⟨r.1, r.2⟩
      left_inv := fun s => rfl
      right_inv := fun r => rfl
      map_add' := fun s t => rfl }
  -- C ≃+ range d
  let fC : C →+ LinearMap.range d :=
    { toFun := fun c => ⟨d c.1, c.1, rfl⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hinj : Function.Injective fC := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hdc : d c.1 = 0 := congrArg Subtype.val hc
    have hS : c.1 ∈ Sg := by
      change c.1 ∈ LinearMap.range a
      rw [h2]; exact hdc
    have := hC.disjoint.le_bot ⟨hS, c.2⟩
    exact Subtype.ext ((Submodule.mem_bot _).1 this)
  have hsurj : Function.Surjective fC := by
    rintro ⟨w, u, rfl⟩
    obtain ⟨⟨s, c⟩, hsc⟩ := eSC.surjective u
    refine ⟨c, Subtype.ext ?_⟩
    change d c.1 = d u
    rw [← hsc]
    change d c.1 = d (s.1 + c.1)
    have hs : d s.1 = 0 := by
      have : s.1 ∈ LinearMap.range a := s.2
      rw [h2] at this; exact this
    rw [map_add, hs, zero_add]
  let eC : C ≃+ LinearMap.range d := AddEquiv.ofBijective fC ⟨hinj, hsurj⟩
  exact ⟨eSC.symm.toAddEquiv.trans (AddEquiv.prodCongr (eS.trans e1.symm)
    (eC.trans e3))⟩

theorem Hmap_two (A : Rep ℤ G) (n : ℕ) :
    (groupCohomology.functor ℤ G n).map (𝟙 A + 𝟙 A) = 𝟙 _ + 𝟙 _ := by
  change HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℤ G).map (𝟙 A + 𝟙 A)) n = _
  rw [Functor.map_add, HomologicalComplex.homologyMap_add, CategoryTheory.Functor.map_id,
    HomologicalComplex.homologyMap_id]
  rfl

theorem triv_two_zero : (𝟙 (Rep.trivial ℤ G (ZMod 2)) + 𝟙 (Rep.trivial ℤ G (ZMod 2))) = 0 := by
  ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
  change (v : ZMod 2) + v = 0
  rw [← two_mul]
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, zero_mul]

theorem mainT19 (n : ℕ) :
    let V := groupCohomology (signRep χ) n
    let W := groupCohomology (signRep χ) (n + 1)
    let U := groupCohomology (Rep.trivial ℤ G (ZMod 2)) n
    Nonempty (U ≃+ (V ⧸ LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V))) ×
      LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W))) := by
  intro V W U
  have hX := twoX_exact χ
  have E2 := (groupCohomology.mapShortComplex₂_exact hX n).moduleCat_range_eq_ker
  have E3 := (groupCohomology.mapShortComplex₃_exact hX (rfl : n + 1 = n + 1)).moduleCat_range_eq_ker
  have E1 := (groupCohomology.mapShortComplex₁_exact hX (rfl : n + 1 = n + 1)).moduleCat_range_eq_ker
  have hf2 : (groupCohomology.mapShortComplex₂ (twoX χ) n).f = 𝟙 _ + 𝟙 _ := Hmap_two _ n
  have hf1 : (groupCohomology.mapShortComplex₁ hX (rfl : n + 1 = n + 1)).g = 𝟙 _ + 𝟙 _ :=
    Hmap_two _ (n + 1)
  have k2 : ((groupCohomology.mapShortComplex₂ (twoX χ) n).f).hom =
      (LinearMap.id + LinearMap.id : V →ₗ[ℤ] V) := congrArg ModuleCat.Hom.hom hf2
  have k1 : ((groupCohomology.mapShortComplex₁ hX (rfl : n + 1 = n + 1)).g).hom =
      (LinearMap.id + LinearMap.id : W →ₗ[ℤ] W) := congrArg ModuleCat.Hom.hom hf1
  rw [k2] at E2
  rw [k1] at E1
  have h4 : ∀ u : U, u + u = 0 := by
    intro u
    have h := Hmap_two (Rep.trivial ℤ G (ZMod 2)) n
    rw [triv_two_zero, Functor.map_zero] at h
    have := congrArg (fun φ => φ.hom u) h
    simp only [ModuleCat.hom_add, ModuleCat.hom_id, ModuleCat.hom_zero] at this
    exact this.symm
  exact alg (groupCohomology.mapShortComplex₂ (twoX χ) n).g.hom
    (groupCohomology.mapShortComplex₃ hX (rfl : n + 1 = n + 1)).g.hom E2 E3 E1 h4

end OMA.X_mo_316499

theorem OMA.solution : type_of% @OMA.S_mo_316499.main := by
  intro G _ χ n
  exact OMA.X_mo_316499.mainT19 χ n
