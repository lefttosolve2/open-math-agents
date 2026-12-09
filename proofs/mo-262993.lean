import OMAStatements.S_mo_262993

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open OMA.S_mo_262993

universe u

namespace OMA.P_mo_262993

/-- Types, to be given the cocartesian monoidal structure `⊗ = ⨿`, `I = ⊥`. -/
def CT : Type (u + 1) := Type u

instance : Category.{u} CT.{u} := inferInstanceAs (Category.{u} (Type u))
instance : HasLimits CT.{u} := inferInstanceAs (HasLimits (Type u))
instance : HasColimits CT.{u} := inferInstanceAs (HasColimits (Type u))
noncomputable instance : MonoidalCategory CT.{u} := monoidalOfHasFiniteCoproducts CT.{u}

lemma wl (A : CT.{u}) {B B' : CT.{u}} (f : B ⟶ B') : A ◁ f = coprod.map (𝟙 A) f := rfl
lemma wr {A A' : CT.{u}} (f : A ⟶ A') (B : CT.{u}) : f ▷ B = coprod.map f (𝟙 B) := rfl
lemma lu (A : CT.{u}) : (λ_ A).hom = coprod.desc (initial.to A) (𝟙 A) := rfl
lemma ru (A : CT.{u}) : (ρ_ A).hom = coprod.desc (𝟙 A) (initial.to A) := rfl
lemma th {A A' B B' : CT.{u}} (f : A ⟶ A') (g : B ⟶ B') : f ⊗ₘ g = coprod.map f g := rfl

/-! ### Every monoid structure is the codiagonal, so every map is a monoid morphism -/

lemma mul_inl {M : CT.{u}} [MonObj M] : (coprod.inl : M ⟶ M ⨿ M) ≫ MonObj.mul = 𝟙 M := by
  have h2 : (coprod.map (𝟙 M) (MonObj.one : 𝟙_ CT.{u} ⟶ M) : M ⨿ 𝟙_ CT.{u} ⟶ M ⨿ M) ≫
      (MonObj.mul : M ⊗ M ⟶ M) = coprod.desc (𝟙 M) (initial.to M) := MonObj.mul_one M
  calc (coprod.inl : M ⟶ M ⨿ M) ≫ MonObj.mul
      = (coprod.inl : M ⟶ M ⨿ 𝟙_ CT.{u}) ≫
          ((coprod.map (𝟙 M) (MonObj.one : 𝟙_ CT.{u} ⟶ M) : M ⨿ 𝟙_ CT.{u} ⟶ M ⨿ M) ≫
            (MonObj.mul : M ⊗ M ⟶ M)) := by
        rw [coprod.inl_map_assoc, Category.id_comp]
    _ = (coprod.inl : M ⟶ M ⨿ 𝟙_ CT.{u}) ≫ coprod.desc (𝟙 M) (initial.to M) := by
        rw [h2]
        rfl
    _ = 𝟙 M := coprod.inl_desc _ _

lemma mul_inr {M : CT.{u}} [MonObj M] : (coprod.inr : M ⟶ M ⨿ M) ≫ MonObj.mul = 𝟙 M := by
  have h2 : (coprod.map (MonObj.one : 𝟙_ CT.{u} ⟶ M) (𝟙 M) : 𝟙_ CT.{u} ⨿ M ⟶ M ⨿ M) ≫
      (MonObj.mul : M ⊗ M ⟶ M) = coprod.desc (initial.to M) (𝟙 M) := MonObj.one_mul M
  calc (coprod.inr : M ⟶ M ⨿ M) ≫ MonObj.mul
      = (coprod.inr : M ⟶ 𝟙_ CT.{u} ⨿ M) ≫
          ((coprod.map (MonObj.one : 𝟙_ CT.{u} ⟶ M) (𝟙 M) : 𝟙_ CT.{u} ⨿ M ⟶ M ⨿ M) ≫
            (MonObj.mul : M ⊗ M ⟶ M)) := by
        rw [coprod.inr_map_assoc, Category.id_comp]
    _ = (coprod.inr : M ⟶ 𝟙_ CT.{u} ⨿ M) ≫ coprod.desc (initial.to M) (𝟙 M) := by
        rw [h2]
        rfl
    _ = 𝟙 M := coprod.inr_desc _ _

lemma mul_eq {M : CT.{u}} [MonObj M] :
    (MonObj.mul : M ⊗ M ⟶ M) = coprod.desc (𝟙 M) (𝟙 M) := by
  apply coprod.hom_ext
  · exact mul_inl.trans (coprod.inl_desc _ _).symm
  · exact mul_inr.trans (coprod.inr_desc _ _).symm

lemma isMonHom_all {M N : CT.{u}} [MonObj M] [MonObj N] (f : M ⟶ N) : IsMonHom f where
  one_hom := initial.hom_ext _ _
  mul_hom := by
    rw [mul_eq (M := M), mul_eq (M := N), th]
    apply coprod.hom_ext <;> simp

/-! ### The tensor product preserves connected (hence filtered) colimits in each variable -/

noncomputable def tensorLeft_isColimit (Y : CT.{u}) {J : Type u} [SmallCategory J] [IsConnected J]
    {K : J ⥤ CT.{u}} {c : Cocone K} (hc : IsColimit c) :
    IsColimit ((tensorLeft Y).mapCocone c) := by
  have key : ∀ (s : Cocone (K ⋙ tensorLeft Y)) (j j' : J),
      (coprod.inl : Y ⟶ Y ⨿ K.obj j) ≫ s.ι.app j =
        (coprod.inl : Y ⟶ Y ⨿ K.obj j') ≫ s.ι.app j' := by
    intro s
    apply constant_of_preserves_morphisms
      (fun j => (coprod.inl : Y ⟶ Y ⨿ K.obj j) ≫ s.ι.app j)
    intro j₁ j₂ f
    have hw := s.w f
    change coprod.map (𝟙 Y) (K.map f) ≫ s.ι.app j₂ = s.ι.app j₁ at hw
    rw [← hw, coprod.inl_map_assoc, Category.id_comp]
  let j0 : J := Classical.arbitrary J
  let sK : Cocone (K ⋙ tensorLeft Y) → Cocone K := fun s =>
    { pt := s.pt
      ι :=
        { app := fun j => (coprod.inr : K.obj j ⟶ Y ⨿ K.obj j) ≫ s.ι.app j
          naturality := by
            intro j j' f
            have hw := s.w f
            change coprod.map (𝟙 Y) (K.map f) ≫ s.ι.app j' = s.ι.app j at hw
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            rw [← hw, coprod.inr_map_assoc] } }
  refine
    { desc := fun s => (coprod.desc ((coprod.inl : Y ⟶ Y ⨿ K.obj j0) ≫ s.ι.app j0)
        (hc.desc (sK s)) : Y ⨿ c.pt ⟶ s.pt)
      fac := ?_
      uniq := ?_ }
  · intro s j
    change coprod.map (𝟙 Y) (c.ι.app j) ≫ coprod.desc _ _ = s.ι.app j
    rw [coprod.map_desc]
    apply coprod.hom_ext
    · rw [coprod.inl_desc, Category.id_comp]
      exact key s j0 j
    · rw [coprod.inr_desc, hc.fac]
  · intro s m hm
    apply coprod.hom_ext
    · rw [coprod.inl_desc]
      have h0 := hm j0
      change coprod.map (𝟙 Y) (c.ι.app j0) ≫ m = s.ι.app j0 at h0
      rw [← h0, coprod.inl_map_assoc, Category.id_comp]
      rfl
    · rw [coprod.inr_desc]
      apply hc.hom_ext
      intro j
      rw [hc.fac]
      have h0 := hm j
      change coprod.map (𝟙 Y) (c.ι.app j) ≫ m = s.ι.app j at h0
      change c.ι.app j ≫ coprod.inr ≫ m = coprod.inr ≫ s.ι.app j
      rw [← h0, coprod.inr_map_assoc]

noncomputable def tensorRight_isColimit (Y : CT.{u}) {J : Type u} [SmallCategory J] [IsConnected J]
    {K : J ⥤ CT.{u}} {c : Cocone K} (hc : IsColimit c) :
    IsColimit ((tensorRight Y).mapCocone c) := by
  have key : ∀ (s : Cocone (K ⋙ tensorRight Y)) (j j' : J),
      (coprod.inr : Y ⟶ K.obj j ⨿ Y) ≫ s.ι.app j =
        (coprod.inr : Y ⟶ K.obj j' ⨿ Y) ≫ s.ι.app j' := by
    intro s
    apply constant_of_preserves_morphisms
      (fun j => (coprod.inr : Y ⟶ K.obj j ⨿ Y) ≫ s.ι.app j)
    intro j₁ j₂ f
    have hw := s.w f
    change coprod.map (K.map f) (𝟙 Y) ≫ s.ι.app j₂ = s.ι.app j₁ at hw
    rw [← hw, coprod.inr_map_assoc, Category.id_comp]
  let j0 : J := Classical.arbitrary J
  let sK : Cocone (K ⋙ tensorRight Y) → Cocone K := fun s =>
    { pt := s.pt
      ι :=
        { app := fun j => (coprod.inl : K.obj j ⟶ K.obj j ⨿ Y) ≫ s.ι.app j
          naturality := by
            intro j j' f
            have hw := s.w f
            change coprod.map (K.map f) (𝟙 Y) ≫ s.ι.app j' = s.ι.app j at hw
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            rw [← hw, coprod.inl_map_assoc] } }
  refine
    { desc := fun s => (coprod.desc (hc.desc (sK s))
        ((coprod.inr : Y ⟶ K.obj j0 ⨿ Y) ≫ s.ι.app j0) : c.pt ⨿ Y ⟶ s.pt)
      fac := ?_
      uniq := ?_ }
  · intro s j
    change coprod.map (c.ι.app j) (𝟙 Y) ≫ coprod.desc _ _ = s.ι.app j
    rw [coprod.map_desc]
    apply coprod.hom_ext
    · rw [coprod.inl_desc, hc.fac]
    · rw [coprod.inr_desc, Category.id_comp]
      exact key s j0 j
  · intro s m hm
    apply coprod.hom_ext
    · rw [coprod.inl_desc]
      apply hc.hom_ext
      intro j
      rw [hc.fac]
      have h0 := hm j
      change coprod.map (c.ι.app j) (𝟙 Y) ≫ m = s.ι.app j at h0
      change c.ι.app j ≫ coprod.inl ≫ m = coprod.inl ≫ s.ι.app j
      rw [← h0, coprod.inl_map_assoc]
    · rw [coprod.inr_desc]
      have h0 := hm j0
      change coprod.map (c.ι.app j0) (𝟙 Y) ≫ m = s.ι.app j0 at h0
      rw [← h0, coprod.inr_map_assoc, Category.id_comp]
      rfl

lemma presLeft (Y : CT.{u}) : PreservesFilteredColimits (tensorLeft Y) :=
  ⟨fun J _ _ => by
    have := IsFiltered.isConnected J
    exact ⟨fun {K} => preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
      (tensorLeft_isColimit Y (colimit.isColimit K))⟩⟩

lemma presRight (Y : CT.{u}) : PreservesFilteredColimits (tensorRight Y) :=
  ⟨fun J _ _ => by
    have := IsFiltered.isConnected J
    exact ⟨fun {K} => preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
      (tensorRight_isColimit Y (colimit.isColimit K))⟩⟩


/-! ### The witness: `X = PUnit`; the chain has two distinct points in its colimit -/

/-- The object `X = PUnit`. -/
abbrev X1 : CT.{u} := PUnit.{u + 1}

/-- The object `ℕ`. -/
abbrev N1 : CT.{u} := ULift.{u} ℕ

/-- The constant map with value `0`. -/
def c0 : X1.{u} ⟶ N1.{u} := TypeCat.ofHom (fun _ : PUnit.{u + 1} => (ULift.up 0 : ULift.{u} ℕ))

/-- The constant map with value `1`. -/
def c1 : X1.{u} ⟶ N1.{u} := TypeCat.ofHom (fun _ : PUnit.{u + 1} => (ULift.up 1 : ULift.{u} ℕ))

/-- The successor map. -/
def sc : N1.{u} ⟶ N1.{u} :=
  TypeCat.ofHom (fun k : ULift.{u} ℕ => (ULift.up (k.down + 1) : ULift.{u} ℕ))

lemma c0_sc : c0.{u} ≫ sc.{u} = c1.{u} := rfl

/-- The depth map out of the `n`-th stage of the chain. -/
noncomputable def phi : (n : ℕ) → (stage X1.{u} n ⟶ N1.{u})
  | 0 => initial.to N1
  | n + 1 => coprod.desc (initial.to N1) (coprod.desc c0 (phi n ≫ sc) : X1 ⨿ stage X1 n ⟶ N1)

lemma phi_nat : ∀ n : ℕ, stageMap X1.{u} n ≫ phi (n + 1) = phi n
  | 0 => initial.hom_ext _ _
  | n + 1 => by
    have ih := phi_nat n
    change coprod.map (𝟙 (𝟙_ CT.{u})) (coprod.map (𝟙 X1) (stageMap X1 n)) ≫
        coprod.desc (initial.to N1) (coprod.desc c0 (phi (n + 1) ≫ sc)) =
      coprod.desc (initial.to N1) (coprod.desc c0 (phi n ≫ sc))
    rw [coprod.map_desc, coprod.map_desc, ← Category.assoc, ih, Category.id_comp,
      Category.id_comp]
    rfl

/-- The cocone of depth maps. -/
noncomputable def coc : Cocone (Functor.ofSequence (stageMap X1.{u})) where
  pt := N1
  ι := NatTrans.ofSequence (fun n => phi n) (fun n => by
    simp only [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact phi_nat n)

noncomputable def i1 : stage X1.{u} 1 ⟶ geomSeries X1.{u} :=
  colimit.ι (Functor.ofSequence (stageMap X1.{u})) 1

noncomputable def i2 : stage X1.{u} 2 ⟶ geomSeries X1.{u} :=
  colimit.ι (Functor.ofSequence (stageMap X1.{u})) 2

noncomputable def dd : geomSeries X1.{u} ⟶ N1.{u} :=
  colimit.desc (Functor.ofSequence (stageMap X1.{u})) coc

lemma i1_dd : i1.{u} ≫ dd.{u} = phi 1 := (colimit.ι_desc coc.{u} 1).trans rfl

lemma i2_dd : i2.{u} ≫ dd.{u} = phi 2 := (colimit.ι_desc coc.{u} 2).trans rfl

noncomputable def e1 : X1.{u} ⟶ stage X1.{u} 1 :=
  (coprod.inl : X1 ⟶ X1 ⨿ stage X1 0) ≫ (coprod.inr : X1 ⨿ stage X1 0 ⟶ 𝟙_ CT ⨿ (X1 ⨿ stage X1 0))

noncomputable def e2 : X1.{u} ⟶ stage X1.{u} 2 :=
  e1 ≫ (coprod.inr : stage X1 1 ⟶ X1 ⨿ stage X1 1) ≫
    (coprod.inr : X1 ⨿ stage X1 1 ⟶ 𝟙_ CT ⨿ (X1 ⨿ stage X1 1))

lemma e1_phi : e1.{u} ≫ phi 1 = c0 := by
  change ((coprod.inl : X1 ⟶ X1 ⨿ stage X1 0) ≫
      (coprod.inr : X1 ⨿ stage X1 0 ⟶ 𝟙_ CT ⨿ (X1 ⨿ stage X1 0))) ≫
      (coprod.desc (initial.to N1) (coprod.desc c0 (phi 0 ≫ sc)) :
        𝟙_ CT ⨿ (X1 ⨿ stage X1 0) ⟶ N1) = c0
  rw [Category.assoc, coprod.inr_desc, coprod.inl_desc]

lemma e2_phi : e2.{u} ≫ phi 2 = c0 ≫ sc := by
  change (e1 ≫ (coprod.inr : stage X1 1 ⟶ X1 ⨿ stage X1 1) ≫
      (coprod.inr : X1 ⨿ stage X1 1 ⟶ 𝟙_ CT ⨿ (X1 ⨿ stage X1 1))) ≫
      (coprod.desc (initial.to N1) (coprod.desc c0 (phi 1 ≫ sc)) :
        𝟙_ CT ⨿ (X1 ⨿ stage X1 1) ⟶ N1) = c0 ≫ sc
  rw [Category.assoc, Category.assoc, coprod.inr_desc, coprod.inr_desc, ← Category.assoc,
    e1_phi]

lemma toPUnit_ext {W : CT.{u}} (f g : W ⟶ X1.{u}) : f = g :=
  ConcreteCategory.hom_ext (C := Type u) _ _ (fun _ => rfl)

/-- The map to the point. -/
def toX1 (W : CT.{u}) : W ⟶ X1.{u} := TypeCat.ofHom (fun _ => PUnit.unit)

lemma contra (inst : MonObj (geomSeries X1.{u})) (ι : X1.{u} ⟶ geomSeries X1.{u})
    (hfree : ∀ (M : CT.{u}) [MonObj M] (f : X1.{u} ⟶ M),
      ∃! g : geomSeries X1.{u} ⟶ M, IsMonHom g ∧ ι ≫ g = f) : False := by
  let t : geomSeries X1.{u} ⟶ X1.{u} := toX1 _
  have ht : ι ≫ t = 𝟙 X1 := toPUnit_ext _ _
  obtain ⟨g, -, hu⟩ := @hfree (geomSeries X1) inst ι
  have h1 : t ≫ ι = g := hu (t ≫ ι) ⟨isMonHom_all _, by rw [← Category.assoc, ht, Category.id_comp]⟩
  have h2 : 𝟙 (geomSeries X1.{u}) = g := hu (𝟙 _) ⟨isMonHom_all _, Category.comp_id _⟩
  have hid : t ≫ ι = 𝟙 _ := h1.trans h2.symm
  have he : e1.{u} ≫ i1.{u} = e2.{u} ≫ i2.{u} := by
    calc e1 ≫ i1 = (e1 ≫ i1) ≫ (t ≫ ι) := by rw [hid, Category.comp_id]
      _ = ((e1 ≫ i1) ≫ t) ≫ ι := (Category.assoc _ _ _).symm
      _ = ((e2 ≫ i2) ≫ t) ≫ ι := by rw [toPUnit_ext ((e1 ≫ i1) ≫ t) ((e2 ≫ i2) ≫ t)]
      _ = (e2 ≫ i2) ≫ (t ≫ ι) := Category.assoc _ _ _
      _ = e2 ≫ i2 := by rw [hid, Category.comp_id]
  have key : c0.{u} = c1.{u} := by
    calc c0.{u} = (e1 ≫ i1) ≫ dd := by rw [Category.assoc, i1_dd, e1_phi]
      _ = (e2 ≫ i2) ≫ dd := by rw [he]
      _ = c1 := by rw [Category.assoc, i2_dd, e2_phi, c0_sc]
  have h3 := types_congr_hom key PUnit.unit
  simp [c0, c1] at h3

end OMA.P_mo_262993

theorem OMA.solution : type_of% @OMA.S_mo_262993.main := by
  intro h
  obtain ⟨inst, ι, hfree⟩ := h OMA.P_mo_262993.CT (fun Y => OMA.P_mo_262993.presLeft Y)
    (fun Y => OMA.P_mo_262993.presRight Y) OMA.P_mo_262993.X1
  exact OMA.P_mo_262993.contra inst ι hfree
