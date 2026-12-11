import OMAStatements.S_mo_294964

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_294964
open scoped MonoidalCategory

universe u

namespace OMA.Mo294964

private theorem ample_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    HasAmpleLineBundle X := by
  let L := structureModule X
  let M : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    (Scheme.Modules.toPresheafOfModules X).obj L
  let A := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  let F := PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)
  let e₀ : PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M M ≅ M := λ_ M
  let e : tensorPower L 1 ≅ L := F.mapIso e₀ ≪≫ (asIso A.counit).app L
  refine ⟨inferInstance, L, ?_, ?_⟩
  · intro x
    exact ⟨⊤, by simp, ⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩
  · intro x
    refine ⟨1, Nat.zero_lt_one, e.inv, ⊤, isAffineOpen_top X, by simp, fun y => ?_⟩
    constructor
    · intro _
      exact ⟨⊤, by simp, inferInstance⟩
    · intro _
      simp

private theorem bot_cover_iff (X : Scheme.{u}) (U : X.Etale) :
    (⊥ : Sieve U) ∈ X.smallEtaleTopology U ↔ IsEmpty U.left := by
  let Z : Empty → X.Etale := fun _ => U
  let g : ∀ i, Z i ⟶ U := fun i => i.elim
  have hb : Sieve.ofArrows Z g = ⊥ := by
    change Sieve.generate (Presieve.ofArrows Z g) = ⊥
    rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot]
  rw [← hb, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  simp only [Set.iUnion_of_empty]
  constructor
  · intro h
    exact ⟨fun x => (show x ∈ (∅ : Set U.left) from h.symm ▸ Set.mem_univ x)⟩
  · intro h
    exact Set.eq_univ_of_forall (fun x => (h.false x).elim)

end OMA.Mo294964

open OMA.Mo294964

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294964.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let X := padicBase 2
  let f : X ⟶ padicBase 2 := 𝟙 X
  have hflat : FlatCompletion f := by
    intro n
    change Flat (pullback.snd (𝟙 X) (reduction 2 (n + 1)))
    infer_instance
  let Y := specialFiber f
  let j : Y ⟶ Spec (CommRingCat.of (ULift (ZMod 2))) :=
    pullback.snd f (residueInclusion 2)
  have : IsIso j := by
    change IsIso (pullback.snd (𝟙 X) (residueInclusion 2))
    infer_instance
  have : IsAffine Y := IsAffine.of_isIso j
  have hs := (h 2 X f hflat (ample_of_isAffine Y)).2
  let R := ULift ℤ_[2]
  let r : R := 2
  let D : X.Opens := PrimeSpectrum.basicOpen r
  let U : X.Etale := MorphismProperty.Over.mk ⊤ D.ι (by infer_instance)
  have hn : Nonempty U.left := by
    let x₀ : PrimeSpectrum ℤ_[2] := ⟨⊥, Ideal.isPrime_bot⟩
    let x : PrimeSpectrum R := PrimeSpectrum.comap ULift.ringEquiv.toRingHom x₀
    exact ⟨⟨x, (PrimeSpectrum.mem_basicOpen r x).2 (by
      change ((2 : ℤ_[2]) ∉ (⊥ : Ideal ℤ_[2]))
      rw [Ideal.mem_bot]
      exact two_ne_zero)⟩⟩
  have he : IsEmpty ((completionOnEtale f).obj U).left := by
    let i : Y ⟶ X := pullback.fst f (residueInclusion 2)
    change IsEmpty (pullback D.ι i : Scheme)
    have hj : i = j ≫ residueInclusion 2 := by
      have hh := pullback.condition (f := f) (g := residueInclusion 2)
      change i ≫ 𝟙 X = j ≫ residueInclusion 2 at hh
      simpa only [Category.comp_id] using hh
    have hz : (PadicInt.toZMod (p := 2)).ulift r = (0 : ULift (ZMod 2)) := by
      change (PadicInt.toZMod (p := 2)).ulift (2 : R) = 0
      rw [map_ofNat]
      rfl
    have hd : (residueInclusion 2) ⁻¹ᵁ D = ⊥ := by
      change Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := 2)).ulift) ⁻¹ᵁ
        PrimeSpectrum.basicOpen r = ⊥
      rw [SpecMap_preimage_basicOpen]
      change PrimeSpectrum.basicOpen ((PadicInt.toZMod (p := 2)).ulift r) = ⊥
      rw [hz, PrimeSpectrum.basicOpen_zero]
    refine ⟨fun z => ?_⟩
    let a := (pullback.fst D.ι i) z
    let b := j ((pullback.snd D.ι i) z)
    have hab : D.ι a = (residueInclusion 2) b := by
      have hh := congrArg (fun g : pullback D.ι i ⟶ X => g z)
        (pullback.condition (f := D.ι) (g := i))
      simpa only [Scheme.Hom.comp_apply, hj, a, b] using hh
    have hb : b ∈ (residueInclusion 2) ⁻¹ᵁ D := by
      change (residueInclusion 2) b ∈ D
      rw [← hab]
      exact a.property
    rw [hd] at hb
    exact hb
  have hc := (bot_cover_iff _ _).2 he
  rw [← Sieve.functorPushforward_bot (completionOnEtale f) U] at hc
  exact ((bot_cover_iff X U).1 ((hs U ⊥).2 hc)).false hn.some
