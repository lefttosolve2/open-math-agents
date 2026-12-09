import OMAStatements.S_mo_309673

open OMA.S_mo_309673 AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_309673.main := by
  intro X _ _ _ _ x y hy hle
  have hinjx : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
    IsFractionRing.injective _ _
  let e := RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun a b h => hinjx (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let φ : X.presheaf.stalk y →+* X.presheaf.stalk x :=
    (e.symm : (algebraMap (X.presheaf.stalk x) X.functionField).range →+* _).comp
      ((algebraMap (X.presheaf.stalk y) X.functionField).codRestrict _ (fun r => hle ⟨r, rfl⟩))
  have hφ : ∀ r, algebraMap (X.presheaf.stalk x) X.functionField (φ r)
      = algebraMap (X.presheaf.stalk y) X.functionField r := by
    intro r
    have h2 := congrArg Subtype.val (e.apply_symm_apply
      ((algebraMap (X.presheaf.stalk y) X.functionField).codRestrict _ (fun r => hle ⟨r, rfl⟩) r))
    exact h2
  let α : ∀ z : X, X.presheaf.stalk z ⟶ X.presheaf.stalk (genericPoint X) := fun z =>
    X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)
  let φ' : X.presheaf.stalk y ⟶ X.presheaf.stalk x := CommRingCat.ofHom φ
  have hφ' : φ' ≫ α x = α y := CommRingCat.hom_ext (RingHom.ext hφ)
  let ι : Spec (X.presheaf.stalk (genericPoint X)) ⟶ Spec (X.presheaf.stalk x) := Spec.map (α x)
  have hS : ∀ z : X, Spec.map (α z) ≫ X.fromSpecStalk z = X.fromSpecStalk (genericPoint X) :=
    fun z => Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec X).specializes trivial)
  have hdom : IsDominant ι := by
    refine ⟨?_⟩
    show DenseRange (PrimeSpectrum.comap (α x).hom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro a ha
    have ha' : (algebraMap (X.presheaf.stalk x) X.functionField) a = 0 := ha
    have : a = 0 := hinjx (by rw [ha', map_zero])
    simp [this]
  have hcomp : ι ≫ Spec.map φ' ≫ X.fromSpecStalk y = ι ≫ X.fromSpecStalk x := by
    have h1 : ι ≫ Spec.map φ' = Spec.map (α y) := by
      change Spec.map (α x) ≫ Spec.map φ' = _
      rw [← Spec.map_comp, hφ']
    rw [← Category.assoc, h1]
    exact (hS y).trans (hS x).symm
  have heq : Spec.map φ' ≫ X.fromSpecStalk y = X.fromSpecStalk x :=
    ext_of_isDominant ι hcomp
  have hsp : x ⤳ y := by
    let cp : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint (X.presheaf.stalk x)
    have h3 : X.fromSpecStalk y (Spec.map φ' cp) = x := by
      rw [← Scheme.Hom.comp_apply, heq]
      exact Scheme.fromSpecStalk_closedPoint
    have h4 : x ∈ Set.range (X.fromSpecStalk y) := ⟨_, h3⟩
    rw [Scheme.range_fromSpecStalk] at h4
    exact h4
  exact hy (specializes_iff_mem_closure.mp hsp)
