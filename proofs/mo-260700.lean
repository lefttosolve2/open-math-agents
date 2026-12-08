import OMAStatements.S_mo_260700

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open OMA.S_mo_260700
open HomologicalComplex
open scoped ZeroObject

namespace OMA_Helpers

noncomputable section

abbrev W := FGModuleCat.{0} ℚ
abbrev V := SmallModel.{0} W

def eV : V ≌ W := (equivSmallModel W).symm

local instance : Preadditive V := Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful eV.functor)

local instance : eV.functor.Additive := by
  exact Functor.FullyFaithful.additive_ofFullyFaithful _

local instance : HasFiniteProducts V := by
  constructor
  intro n
  exact Adjunction.hasLimitsOfShape_of_equivalence eV.functor

local instance : Abelian V := abelianOfEquivalence eV.functor

local instance : HasDerivedCategory.{0} V := HasDerivedCategory.standard V

abbrev T₀ := DerivedCategory V
abbrev K := CochainComplex V ℤ
abbrev G := Discrete ℤ ⥤ V

def graded : G ⥤ K where
  obj X :=
    { X := fun n => X.obj ⟨n⟩
      d := fun _ _ => 0 }
  map f :=
    { f := fun n => f.app ⟨n⟩ }

local instance : graded.Additive where
  map_add := by
    intros
    ext n
    rfl

local instance (M : W) : Projective M := by
  constructor
  intro X Y f g hg
  let F : W ⥤ ModuleCat ℚ := forget₂ _ _
  have : F.Full := inferInstance
  have : F.Faithful := inferInstance
  have : Epi (F.map g) := inferInstance
  let : Projective (F.obj M) := ModuleCat.projective_of_categoryTheory_projective _
  refine ⟨F.preimage (Projective.factorThru (F.map f) (F.map g)), ?_⟩
  apply F.map_injective
  rw [F.map_comp, F.map_preimage, Projective.factorThru_comp]

local instance (M : V) : Projective M :=
  (eV.map_projective_iff M).mp inferInstance


local instance (X : G) : (graded.obj X).IsKProjective := by
  constructor
  intro L f hL
  have ep (i : ℤ) : Epi (L.sc i).toCycles :=
    (ShortComplex.exact_iff_epi_toCycles _).mp ((L.exactAt_iff i).mp ((L.acyclic_iff.mp hL) i))
  have hz (i : ℤ) : f.f i ≫ L.d i (i+1) = 0 := by
    rw [f.comm i (i+1)]
    exact zero_comp
  let f' (i : ℤ) : (graded.obj X).X i ⟶ L.cycles i :=
    L.liftCycles (f.f i) (i+1) (by simp) (hz i)
  let t (i : ℤ) : (graded.obj X).X i ⟶ L.X ((ComplexShape.up ℤ).prev i) :=
    @Projective.factorThru _ _ _ _ _ (by infer_instance) (f' i) (L.sc i).toCycles (ep i)
  have ht (i : ℤ) : t i ≫ (L.sc i).f = f.f i := by
    have he : t i ≫ (L.sc i).toCycles = f' i :=
      @Projective.factorThru_comp _ _ _ _ _ (by infer_instance) (f' i) (L.sc i).toCycles (ep i)
    have h₁ := congrArg (fun q : (L.sc i).X₁ ⟶ (L.sc i).X₂ => t i ≫ q)
      (L.sc i).toCycles_i.symm
    have h₂ := (Category.assoc (t i) (L.sc i).toCycles (L.sc i).iCycles).symm
    have h₃ := congrArg (fun q => q ≫ (L.sc i).iCycles) he
    exact h₁.trans (h₂.trans (h₃.trans (L.liftCycles_i _ _ _ _)))
  classical
  refine ⟨{ hom := fun i j =>
              if h : (ComplexShape.up ℤ).prev i = j then t i ≫ eqToHom (congrArg L.X h) else 0
            zero := ?_
            comm := ?_ }⟩
  · intro i j h
    have hh : (ComplexShape.up ℤ).prev i = i-1 := by simp
    have hn : (ComplexShape.up ℤ).prev i ≠ j := by
      intro hj
      rw [hh] at hj
      apply h
      change j + 1 = i
      omega
    rw [dif_neg hn]
  · intro i
    have hr : (ComplexShape.up ℤ).Rel ((ComplexShape.up ℤ).prev i) i := by
      rw [show (ComplexShape.up ℤ).prev i = i-1 by simp]
      simp
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) by simp), prevD_eq _ hr, dif_pos rfl]
    change f.f i = 0 ≫ _ + (t i ≫ 𝟙 _) ≫ _ + 0
    erw [zero_comp, zero_add, add_zero, Category.comp_id]
    exact (ht i).symm

abbrev qK := HomotopyCategory.quotient V (ComplexShape.up ℤ)

abbrev F : G ⥤ T₀ := (graded ⋙ qK) ⋙ DerivedCategory.Qh

local instance : F.Full where
  map_surjective {X Y} a := by
    obtain ⟨b, hb⟩ := (CochainComplex.IsKProjective.Qh_map_bijective (graded.obj X)
      (qK.obj (graded.obj Y))).2 a
    obtain ⟨f, rfl⟩ := qK.map_surjective b
    refine ⟨Discrete.natTrans (fun i => f.f i.as), ?_⟩
    have he : graded.map (Discrete.natTrans (fun i => f.f i.as)) = f := by
      ext n
      rfl
    change DerivedCategory.Qh.map (qK.map (graded.map _)) = a
    rw [he, hb]

local instance : F.Faithful where
  map_injective {X Y} f g h := by
    change DerivedCategory.Qh.map (qK.map (graded.map f)) =
      DerivedCategory.Qh.map (qK.map (graded.map g)) at h
    have eq := (CochainComplex.IsKProjective.Qh_map_bijective (graded.obj X)
      (qK.obj (graded.obj Y))).1 h
    let ho := HomotopyCategory.homotopyOfEq (graded.map f) (graded.map g) eq
    ext ⟨n⟩
    exact (by
      have hh := ho.comm n
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n+1) by simp),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (n-1) n by simp)] at hh
      change (graded.map f).f n = 0 ≫ _ + _ ≫ 0 + (graded.map g).f n at hh
      erw [zero_comp, comp_zero, add_zero, zero_add] at hh
      exact hh : f.app ⟨n⟩ = g.app ⟨n⟩)

def fromHomology (L : K) :
    graded.obj (Discrete.functor (fun n => L.homology n)) ⟶ L where
  f n := by
    change L.homology n ⟶ L.X n
    exact Projective.factorThru (𝟙 (L.homology n)) (L.homologyπ n) ≫ L.iCycles n
  comm' i j _ := by
    change (_ ≫ L.iCycles i) ≫ L.d i j = 0 ≫ _
    exact (Category.assoc _ _ _).trans (by erw [L.iCycles_d, comp_zero, zero_comp])

local instance (L : K) : QuasiIso (fromHomology L) := by
  rw [quasiIso_iff]
  intro n
  let M := graded.obj (Discrete.functor (fun n => L.homology n))
  let p := Projective.factorThru (𝟙 (L.homology n)) (L.homologyπ n)
  have hi : IsIso (M.iCycles n) := M.isIso_iCycles n (n+1) (by simp) rfl
  have hp : IsIso (M.homologyπ n) := M.isIso_homologyπ (n-1) n (by simp) rfl
  have h : cyclesMap (fromHomology L) n = M.iCycles n ≫ p := by
    apply (cancel_mono (L.iCycles n)).1
    rw [cyclesMap_i]
    exact (Category.assoc _ _ _).symm
  have e : M.homologyπ n ≫ homologyMap (fromHomology L) n = M.iCycles n := by
    rw [homologyπ_naturality, h]
    change (_ ≫ p) ≫ L.homologyπ n = _
    refine (Category.assoc _ _ _).trans ?_
    have he : p ≫ L.homologyπ n = 𝟙 (M.X n) := Projective.factorThru_comp _ _
    exact (congrArg (fun q : M.X n ⟶ M.X n => M.iCycles n ≫ q) he).trans (Category.comp_id _)
  have hc : IsIso (M.homologyπ n ≫ homologyMap (fromHomology L) n) := e.symm ▸ hi
  exact ⟨⟨IsIso.of_isIso_comp_left (M.homologyπ n) (homologyMap (fromHomology L) n)⟩⟩

local instance : F.EssSurj where
  mem_essImage Z := by
    let L := (DerivedCategory.Q (C := V)).objPreimage Z
    exact ⟨Discrete.functor (fun n => L.homology n),
      ⟨(DerivedCategory.quotientCompQhIso V).app _ ≪≫
        asIso (DerivedCategory.Q.map (fromHomology L)) ≪≫
        DerivedCategory.Q.objObjPreimageIso Z⟩⟩

universe u v

section Lift

local instance (C : Type) [SmallCategory C] : Category.{0} (ULift.{u} C) :=
  uliftCategory C

abbrev Lift (C : Type) [SmallCategory C] : Type u := ULiftHom.{v} (ULift.{u} C)

def eLift (C : Type) [SmallCategory C] : C ≌ Lift.{u,v} C :=
  ULiftHomULiftCategory.equiv.{v,u,0,0} C

abbrev up (C : Type) [SmallCategory C] := (eLift.{u,v} C).functor
abbrev down (C : Type) [SmallCategory C] := (eLift.{u,v} C).inverse

variable (C : Type) [SmallCategory C] [Preadditive C]

local instance : Preadditive (Lift.{u,v} C) :=
  Preadditive.ofFullyFaithful (eLift.{u,v} C).fullyFaithfulInverse

local instance : (down.{u,v} C).Additive :=
  Functor.FullyFaithful.additive_ofFullyFaithful _

local instance : (up.{u,v} C).Additive := by
  constructor
  intro X Y f g
  apply (down C).map_injective
  rw [(down C).map_add]
  rfl

local instance [HasZeroObject C] : HasZeroObject (Lift.{u,v} C) :=
  ⟨⟨(up C).obj (0 : C), (IsZero.iff_id_eq_zero _).2 (by
    rw [← (up C).map_id, (IsZero.iff_id_eq_zero _).mp (isZero_zero C), (up C).map_zero])⟩⟩

variable [HasShift C ℤ]

abbrev sl (n : ℤ) := down.{u,v} C ⋙ shiftFunctor C n ⋙ up.{u,v} C

local instance : HasShift (Lift.{u,v} C) ℤ :=
  HasShift.induced (up C) ℤ (sl C) (fun _ => Iso.refl _)

local instance [∀ n : ℤ, (shiftFunctor C n).Additive] (n : ℤ) :
    (shiftFunctor (Lift.{u,v} C) n).Additive :=
  inferInstanceAs ((sl C n).Additive)

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

def lowerTriangle (P : Triangle (Lift.{u,v} C)) : Triangle C :=
  Triangle.mk ((down C).map P.mor₁) ((down C).map P.mor₂) ((down C).map P.mor₃)


local instance : Pretriangulated (Lift.{u,v} C) where
  distinguishedTriangles := {P | lowerTriangle C P ∈ distTriang C}
  isomorphic_distinguished P hP Q i := by
    change lowerTriangle C Q ∈ distTriang C
    refine isomorphic_distinguished _ hP _ (Triangle.isoMk _ _
      ((down C).mapIso (Triangle.π₁.mapIso i))
      ((down C).mapIso (Triangle.π₂.mapIso i))
      ((down C).mapIso (Triangle.π₃.mapIso i)) ?_ ?_ ?_)
    · exact congrArg (fun f => (down C).map f) i.hom.comm₁
    · exact congrArg (fun f => (down C).map f) i.hom.comm₂
    · exact congrArg (fun f => (down C).map f) i.hom.comm₃
  contractible_distinguished X := by
    change lowerTriangle C (contractibleTriangle X) ∈ distTriang C
    let Z : Lift.{u,v} C := 0
    have hz : IsZero ((down C).obj Z) :=
      (IsZero.iff_id_eq_zero _).2 (by
        rw [← (down C).map_id, (IsZero.iff_id_eq_zero _).mp (isZero_zero _),
          (down C).map_zero])
    refine isomorphic_distinguished _ (contractible_distinguished ((down C).obj X)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) hz.isoZero ?_ ?_ ?_)
    · change (down C).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      simp
    · change (down C).map (0 : X ⟶ Z) ≫ hz.isoZero.hom = 𝟙 _ ≫ 0
      simp
    · change (down C).map (0 : Z ⟶ X⟦(1 : ℤ)⟧) ≫ _ = hz.isoZero.hom ≫ 0
      erw [(down C).map_zero, zero_comp, comp_zero]
  distinguished_cocone_triangle f := by
    obtain ⟨Z, g, h, hh⟩ := distinguished_cocone_triangle ((down C).map f)
    exact ⟨(up C).obj Z, (up C).map g, (up C).map h, hh⟩
  rotate_distinguished_triangle P := by
    change lowerTriangle C P ∈ distTriang C ↔ lowerTriangle C P.rotate ∈ distTriang C
    rw [rotate_distinguished_triangle]
    have eq : lowerTriangle C P.rotate = (lowerTriangle C P).rotate := by
      change Triangle.mk _ _ ((down C).map (-P.mor₁⟦(1 : ℤ)⟧')) = _
      erw [(down C).map_neg]
      rfl
    rw [eq]
  complete_distinguished_triangle_morphism P Q hP hQ a b eq := by
    have e : (lowerTriangle C P).mor₁ ≫ (down C).map b =
        (down C).map a ≫ (lowerTriangle C Q).mor₁ :=
      congrArg (fun f => (down C).map f) eq
    obtain ⟨c, hc, hc'⟩ := complete_distinguished_triangle_morphism
      (lowerTriangle C P) (lowerTriangle C Q) hP hQ _ _ e
    exact ⟨(up C).map c, (down C).map_injective hc, (down C).map_injective hc'⟩

local instance [IsTriangulated C] : IsTriangulated (Lift.{u,v} C) where
  octahedron_axiom {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃} comm
      {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃ {v₁₃ w₁₃} h₁₃ := by
    let D := down.{u,v} C
    have e : D.map u₁₂ ≫ D.map u₂₃ = D.map u₁₃ :=
      congrArg (fun f => D.map f) comm
    change Triangle.mk (D.map u₁₂) (D.map v₁₂) (D.map w₁₂) ∈ distTriang C at h₁₂
    change Triangle.mk (D.map u₂₃) (D.map v₂₃) (D.map w₂₃) ∈ distTriang C at h₂₃
    change Triangle.mk (D.map u₁₃) (D.map v₁₃) (D.map w₁₃) ∈ distTriang C at h₁₃
    obtain ⟨o⟩ := IsTriangulated.octahedron_axiom e h₁₂ h₂₃ h₁₃
    exact ⟨⟨(up C).map o.m₁, (up C).map o.m₃, D.map_injective o.comm₁,
      D.map_injective o.comm₂, D.map_injective o.comm₃, D.map_injective o.comm₄, o.mem⟩⟩

local instance [HasFiniteProducts C] : HasFiniteProducts (Lift.{u,v} C) := by
  constructor
  intro n
  exact Adjunction.hasLimitsOfShape_of_equivalence (down.{u,v} C)

local instance (M : G) : Projective M := by
  constructor
  intro X Y f g hg
  have ep (i : Discrete ℤ) := ((NatTrans.epi_iff_epi_app g).mp hg) i
  let s (i : Discrete ℤ) := @Projective.factorThru _ _ _ _ _ (by infer_instance) (f.app i) (g.app i) (ep i)
  refine ⟨Discrete.natTrans s, ?_⟩
  ext i
  exact @Projective.factorThru_comp _ _ _ _ _ (by infer_instance) (f.app i) (g.app i) (ep i)

local instance (M : Lift.{u,v} G) : Projective M :=
  ((eLift.{u,v} G).symm.map_projective_iff M).mp inferInstance

abbrev Ts := Lift.{u,v} T₀
abbrev As := Lift.{u,v} G

local instance : Abelian As.{u,v} := abelianOfEquivalence (down.{u,v} G)

abbrev incl : As.{u,v} ⥤ Ts.{u,v} := down G ⋙ F ⋙ up T₀

lemma admissible : IsAdmissible As.{u,v} incl := by
  intro S hS
  let s := (hS.splittingOfProjective).map incl
  refine ⟨0, isomorphic_distinguished _ (binaryBiproductTriangle_distinguished _ _) _
    (Triangle.isoMk _ _ (Iso.refl _) s.isoBinaryBiproduct (Iso.refl _) ?_ ?_ ?_)⟩
  · change (S.map incl).f ≫ biprod.lift s.r (S.map incl).g = 𝟙 _ ≫ biprod.inl
    rw [Category.id_comp]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, biprod.inl_fst, s.f_r]
    · rw [Category.assoc, biprod.lift_snd, biprod.inl_snd, (S.map incl).zero]
  · change (S.map incl).g ≫ 𝟙 _ = biprod.lift s.r (S.map incl).g ≫ biprod.snd
    rw [Category.comp_id, biprod.lift_snd]
  · erw [zero_comp, comp_zero]

lemma stable : IsStableUnderExtension As.{u,v} incl := by
  intro X Y Z f g h hh
  exact ⟨incl.objPreimage Z, ⟨incl.objObjPreimageIso Z⟩⟩

def W₁ : W := ⟨ModuleCat.of ℚ ℚ, (ModuleCat.isFG_iff _).2 inferInstance⟩

lemma W₁_nonzero : (𝟙 W₁ : W₁ ⟶ W₁) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : W₁ ⟶ W₁ => ((forget₂ W (ModuleCat ℚ)).map f).hom (1 : ℚ)) h
  change (1 : ℚ) = 0 at hh
  exact one_ne_zero hh

def gradedUnit : G := Discrete.functor (fun _ => eV.inverse.obj W₁)

lemma gradedUnit_nonzero : (𝟙 gradedUnit : gradedUnit ⟶ gradedUnit) ≠ 0 := by
  intro h
  have hm := congrArg (fun f : gradedUnit ⟶ gradedUnit => f.app ⟨0⟩) h
  have hv : (𝟙 (eV.inverse.obj W₁) : _ ⟶ _) = 0 := hm
  have ha := eV.counitIso.app W₁
  apply W₁_nonzero
  have hh := congrArg (fun f => eV.functor.map f) hv
  rw [eV.functor.map_id, eV.functor.map_zero] at hh
  exact (IsZero.iff_id_eq_zero _).mp (((IsZero.iff_id_eq_zero _).mpr hh).of_iso ha.symm)

theorem contradictionOf
    (h : ∀ (T : Type u) [Category.{v} T] [HasZeroObject T] [HasShift T ℤ]
      [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive]
      [Pretriangulated T] [IsTriangulated T]
      (A : Type u) [Category.{v} A] [Abelian A]
      (ι : A ⥤ T) [ι.Full] [ι.Faithful] [ι.Additive],
      IsAdmissible A ι → IsStableUnderExtension A ι →
      ∀ (X Y : A) (δ : ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧),
        ∃ e : YonedaExt1 A X Y, TriangleRealizes1 ι e δ) : False := by
  let Y := (up.{u,v} G).obj gradedUnit
  let Z := (incl.obj Y)⟦(1 : ℤ)⟧
  let X := incl.objPreimage Z
  let i := incl.objObjPreimageIso Z
  obtain ⟨e, he⟩ := h Ts.{u,v} As.{u,v} incl admissible stable X Y i.hom
  have hepi : Epi (incl.map e.g) := by
    let s := (e.shortExact.splittingOfProjective).map incl
    exact s.epi_g
  have hz : incl.map e.g ≫ i.hom = 0 :=
    comp_distTriang_mor_zero₂₃ _ he
  have hi : i.hom = 0 := (cancel_epi (incl.map e.g)).1 (hz.trans comp_zero.symm)
  have hz' : 𝟙 Z = 0 := by rw [← i.inv_hom_id, hi, comp_zero]
  let S := shiftFunctor Ts.{u,v} (1 : ℤ)
  have hz'' : 𝟙 (incl.obj Y) = 0 := S.map_injective (by rw [S.map_id, S.map_zero]; exact hz')
  have hy : 𝟙 Y = 0 := incl.map_injective (by rw [incl.map_id, incl.map_zero]; exact hz'')
  apply gradedUnit_nonzero
  have hg := congrArg (fun f => (down.{u,v} G).map f) hy
  rw [(down.{u,v} G).map_id, (down.{u,v} G).map_zero] at hg
  exact hg

end Lift
end
end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260700.main) := by
  intro h
  apply OMA_Helpers.contradictionOf
  intro T _ _ _ _ _ _ _ A _ _ ι _ _ _ ha hs X Y δ
  obtain ⟨φ₁, φ₂, h₁, _, _, _, hbij, _⟩ := h T A ι ha hs X Y
  obtain ⟨x, hx⟩ := hbij.2 δ
  induction x using Quot.ind with
  | mk e => exact ⟨e, hx ▸ h₁ e⟩
