import OMAStatements.S_mo_156626

namespace OMA.S_mo_156626
open CategoryTheory

universe u

lemma fi_comap {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup H) [K.FiniteIndex] :
    (K.comap f).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
  have : K.IsFiniteRelIndex f.range := Subgroup.isFiniteRelIndex_of_finiteIndex
  exact Subgroup.relIndex_ne_zero

lemma W_mk {b : Bool} {G H : ScopedGroup.{u} b} (f : G ⟶ H) (h1 : Function.Injective f.hom.hom)
    (h2 : f.hom.hom.range.FiniteIndex) : finiteIndexInclusions.{u} b f := ⟨h1, h2⟩

lemma W_subtype {b : Bool} {G : ScopedGroup.{u} b} (K : Subgroup G.obj) (hK : K.FiniteIndex)
    (φ : scopedSubgroup G K hK ⟶ G) (hφ : ∀ x : K, φ.hom.hom x = (x : G.obj)) :
    finiteIndexInclusions.{u} b φ := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have h1 := hφ x
    have h2 := hφ y
    exact Subtype.ext (h1.symm.trans (hxy.trans h2))
  · have : φ.hom.hom.range = K := by
      ext y
      simp only [MonoidHom.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        have h1 := hφ x
        exact h1 ▸ x.2
      · intro hy
        exact ⟨⟨y, hy⟩, hφ _⟩
    rw [this]; exact hK

instance instMult (b : Bool) : (finiteIndexInclusions.{u} b).IsMultiplicative where
  id_mem G := by
    refine ⟨fun x y h => h, ?_⟩
    have : (𝟙 G : G ⟶ G).hom.hom.range = ⊤ := MonoidHom.range_eq_top.mpr (fun x => ⟨x, rfl⟩)
    rw [this]; infer_instance
  comp_mem f g hf hg := by
    refine ⟨hg.1.comp hf.1, ?_⟩
    have hr : (f ≫ g).hom.hom.range = f.hom.hom.range.map g.hom.hom := by
      change (g.hom.hom.comp f.hom.hom).range = _
      exact MonoidHom.range_comp _ _
    rw [hr, Subgroup.finiteIndex_iff, Subgroup.index_map_of_injective _ hg.1]
    have := hf.2; have := hg.2
    exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero) (Subgroup.FiniteIndex.index_ne_zero)

lemma hom_ext' {b : Bool} {G H : ScopedGroup.{u} b} {f g : G ⟶ H}
    (h : ∀ x, f.hom.hom x = g.hom.hom x) : f = g := by
  ext x; exact h x

/-- the inverse of an injective hom on its range -/
noncomputable def preimHom {A B : Type*} [Group A] [Group B] (s : A →* B)
    (hs : Function.Injective s) : s.range →* A :=
  (MonoidHom.ofInjective hs).symm.toMonoidHom

lemma s_preimHom {A B : Type*} [Group A] [Group B] (s : A →* B)
    (hs : Function.Injective s) (y : s.range) : s (preimHom s hs y) = y := by
  have := MonoidHom.ofInjective_apply hs (x := preimHom s hs y)
  rw [← this]
  simp [preimHom]

lemma preimHom_s {A B : Type*} [Group A] [Group B] (s : A →* B)
    (hs : Function.Injective s) (x : A) : preimHom s hs ⟨s x, x, rfl⟩ = x := by
  apply hs
  rw [s_preimHom]

instance instRCF (b : Bool) : (finiteIndexInclusions.{u} b).HasRightCalculusOfFractions where
  exists_rightFraction X Y φ := by
    have hfi := φ.hs.2
    have := fi_comap φ.f.hom.hom φ.s.hom.hom.range
    let K := φ.s.hom.hom.range.comap φ.f.hom.hom
    refine ⟨{ X' := scopedSubgroup X K this
              s := ObjectProperty.homMk (GrpCat.ofHom K.subtype)
              hs := W_subtype K this _ (fun x => rfl)
              f := ObjectProperty.homMk (GrpCat.ofHom
                ((preimHom _ φ.hs.1).comp
                  ((φ.f.hom.hom.comp K.subtype).codRestrict _ (fun x => x.2)))) }, ?_⟩
    apply hom_ext'
    intro x
    let y : K := x
    exact (s_preimHom φ.s.hom.hom φ.hs.1 ⟨φ.f.hom.hom y.1, y.2⟩).symm
  ext X Y Y' f₁ f₂ s hs h := by
    refine ⟨X, 𝟙 X, MorphismProperty.id_mem _ _, ?_⟩
    rw [Category.id_comp, Category.id_comp]
    apply hom_ext'
    intro x
    apply hs.1
    have := congrArg (fun φ => φ.hom.hom x) h
    exact this

lemma loc_eq_iff {b : Bool} {G H : ScopedGroup.{u} b} (f g : VirtualHom G.obj H.obj) :
    f.localize (G := G) (H := H) = g.localize (G := G) (H := H) ↔ f.Agree g := by
  unfold VirtualHom.localize
  rw [MorphismProperty.RightFraction.map_eq_iff]
  constructor
  · rintro ⟨Z, t₁, t₂, h1, h2, hW⟩
    have hfi := hW.2
    refine ⟨(t₁ ≫ f.fraction.s).hom.hom.range, hfi, ?_, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact (t₁.hom.hom z).2
    · rintro _ ⟨z, rfl⟩
      have e := congrArg (fun φ => φ.hom.hom z) h1
      rw [e]
      exact (t₂.hom.hom z).2
    · rintro ⟨_, z, rfl⟩
      have e1 := congrArg (fun φ => φ.hom.hom z) h1
      have e2 := congrArg (fun φ => φ.hom.hom z) h2
      have a1 : (⟨(t₁ ≫ f.fraction.s).hom.hom z, (t₁.hom.hom z).2⟩ : f.domain) = t₁.hom.hom z := rfl
      have a2 : (⟨(t₁ ≫ f.fraction.s).hom.hom z, e1 ▸ (t₂.hom.hom z).2⟩ : g.domain) = t₂.hom.hom z :=
        Subtype.ext e1
      rw [a2]
      exact e2
  · rintro ⟨K, hK, hf, hg, h⟩
    refine ⟨scopedSubgroup G K hK, ObjectProperty.homMk (GrpCat.ofHom (Subgroup.inclusion hf)),
      ObjectProperty.homMk (GrpCat.ofHom (Subgroup.inclusion hg)), ?_, ?_, ?_⟩
    · exact hom_ext' (fun x => rfl)
    · exact hom_ext' (fun x => h x)
    · exact W_subtype K hK _ (fun x => rfl)

lemma loc_surj {b : Bool} {G H : ScopedGroup.{u} b}
    (m : (finiteIndexInclusions.{u} b).Q.obj G ⟶ (finiteIndexInclusions.{u} b).Q.obj H) :
    ∃ f : VirtualHom G.obj H.obj, f.localize (G := G) (H := H) = m := by
  obtain ⟨φ, rfl⟩ := Localization.exists_rightFraction (finiteIndexInclusions.{u} b).Q
    (finiteIndexInclusions.{u} b) m
  let f : VirtualHom G.obj H.obj :=
    { domain := φ.s.hom.hom.range
      finiteIndex := φ.hs.2
      hom := φ.f.hom.hom.comp (preimHom _ φ.hs.1) }
  refine ⟨f, ?_⟩
  unfold VirtualHom.localize
  rw [MorphismProperty.RightFraction.map_eq_iff]
  let t₁ : φ.X' ⟶ f.fraction.X' :=
    ObjectProperty.homMk (GrpCat.ofHom (φ.s.hom.hom.rangeRestrict))
  have e1 : t₁ ≫ f.fraction.s = 𝟙 _ ≫ φ.s := hom_ext' (fun x => rfl)
  refine ⟨φ.X', t₁, 𝟙 _, e1, ?_, ?_⟩
  · refine hom_ext' (fun x => ?_)
    change φ.f.hom.hom (preimHom _ φ.hs.1 ⟨φ.s.hom.hom x, x, rfl⟩) = φ.f.hom.hom x
    rw [preimHom_s]
  · rw [e1, Category.id_comp]; exact φ.hs

lemma loc_comp {b : Bool} {G H K : ScopedGroup.{u} b} (f : VirtualHom G.obj H.obj)
    (g : VirtualHom H.obj K.obj) :
    ∃ h : VirtualHom G.obj K.obj, f.Composes g h ∧
      h.localize (G := G) (H := K) =
        f.localize (G := G) (H := H) ≫ g.localize (G := H) (H := K) := by
  have := f.finiteIndex
  have := g.finiteIndex
  have hc := fi_comap f.hom g.domain
  let D : Subgroup G.obj := (g.domain.comap f.hom).map f.domain.subtype
  have hD : D.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hDf : D ≤ f.domain := Subgroup.map_subtype_le _
  let a : D →* f.domain := Subgroup.inclusion hDf
  have ha : ∀ x : D, f.hom (a x) ∈ g.domain := by
    rintro ⟨_, y, hy, rfl⟩
    exact hy
  let bb : D →* g.domain := (f.hom.comp a).codRestrict _ ha
  let h : VirtualHom G.obj K.obj := { domain := D, finiteIndex := hD, hom := g.hom.comp bb }
  refine ⟨h, ⟨fun x => ?_, fun x hx hy => rfl⟩, ?_⟩
  · constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  · let L := (finiteIndexInclusions.{u} b).Q
    have hinv := Localization.inverts L (finiteIndexInclusions.{u} b) _ h.fraction.hs
    unfold VirtualHom.localize
    rw [← cancel_epi (L.map h.fraction.s), MorphismProperty.RightFraction.map_s_comp_map]
    let A : h.fraction.X' ⟶ f.fraction.X' := ObjectProperty.homMk (GrpCat.ofHom a)
    let B : h.fraction.X' ⟶ g.fraction.X' := ObjectProperty.homMk (GrpCat.ofHom bb)
    have e1 : h.fraction.s = A ≫ f.fraction.s := hom_ext' (fun x => rfl)
    have e2 : A ≫ f.fraction.f = B ≫ g.fraction.s := hom_ext' (fun x => rfl)
    have e3 : h.fraction.f = B ≫ g.fraction.f := hom_ext' (fun x => rfl)
    rw [e1, L.map_comp, Category.assoc, ← Category.assoc (L.map f.fraction.s),
      MorphismProperty.RightFraction.map_s_comp_map, ← Category.assoc, ← L.map_comp, e2,
      L.map_comp, Category.assoc, MorphismProperty.RightFraction.map_s_comp_map, ← L.map_comp, e3]

abbrev G1 (b : Bool) : ScopedGroup.{u} b := ⟨GrpCat.of PUnit, fun _ => inferInstance⟩
abbrev G2 (b : Bool) : ScopedGroup.{u} b :=
  ⟨GrpCat.of (ULift.{u} (Multiplicative (ZMod 2))), fun _ => inferInstance⟩

lemma not_2of3 (b : Bool) : ¬ (finiteIndexInclusions.{u} b).HasTwoOutOfThreeProperty := by
  intro hW
  let f : G1 b ⟶ G2 b := ObjectProperty.homMk (GrpCat.ofHom 1)
  let g : G2 b ⟶ G1 b := ObjectProperty.homMk (GrpCat.ofHom 1)
  have hf : finiteIndexInclusions.{u} b f := by
    refine ⟨fun x y _ => Subsingleton.elim x y, ?_⟩
    change (Subgroup.FiniteIndex (_ : Subgroup (ULift.{u} (Multiplicative (ZMod 2)))))
    infer_instance
  have hfg : finiteIndexInclusions.{u} b (f ≫ g) := by
    refine ⟨fun x y _ => Subsingleton.elim x y, ?_⟩
    change (Subgroup.FiniteIndex (_ : Subgroup PUnit))
    infer_instance
  have hg := hW.of_precomp f g hf hfg
  have := hg.1 (a₁ := ULift.up (Multiplicative.ofAdd 0)) (a₂ := ULift.up (Multiplicative.ofAdd 1)) rfl
  have := congrArg (fun x => Multiplicative.toAdd (ULift.down x)) this
  simp at this

end OMA.S_mo_156626

theorem OMA.solution : type_of% @OMA.S_mo_156626.main := by
  intro b
  exact ⟨inferInstance, fun G H m => OMA.S_mo_156626.loc_surj m,
    fun G H f g => OMA.S_mo_156626.loc_eq_iff f g,
    fun G H K f g => OMA.S_mo_156626.loc_comp f g, OMA.S_mo_156626.not_2of3 b⟩
