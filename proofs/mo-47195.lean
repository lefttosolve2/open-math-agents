import OMAStatements.S_mo_47195
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMAAux

variable (R : Type) [CommRing R] [IsDomain R]

abbrev Idx := {s : R // s ≠ 0}

instance : Preorder (Idx R) where
  le s t := s.1 ∣ t.1
  le_refl s := dvd_refl s.1
  le_trans _ _ _ h1 h2 := dvd_trans h1 h2

instance : Nonempty (Idx R) := ⟨⟨1, one_ne_zero⟩⟩

instance : IsDirected (Idx R) (· ≤ ·) where
  directed s t := ⟨⟨s.1 * t.1, mul_ne_zero s.2 t.2⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩

example : IsFiltered (Idx R) := inferInstance

variable {R}

noncomputable def amap {s t : R} (h : s ∣ t) : Localization.Away s →+* Localization.Away t :=
  IsLocalization.Away.lift s (g := algebraMap R (Localization.Away t))
    (isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit t))

omit [IsDomain R] in
lemma amap_comp {s t : R} (h : s ∣ t) :
    (amap h).comp (algebraMap R (Localization.Away s)) = algebraMap R (Localization.Away t) :=
  IsLocalization.Away.lift_comp _ _

omit [IsDomain R] in
lemma away_ext {s : R} {T : Type} [CommRing T] (f g : Localization.Away s →+* T)
    (h : f.comp (algebraMap R _) = g.comp (algebraMap R _)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers s) h

variable (R)

noncomputable def F : Idx R ⥤ CommRingCat.{0} where
  obj s := CommRingCat.of (Localization.Away s.1)
  map {s t} h := CommRingCat.ofHom (amap (leOfHom h))
  map_id s := by
    ext1; apply away_ext
    simp [amap_comp]
  map_comp {a b c} f g := by
    ext1; apply away_ext
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc, amap_comp]

noncomputable def kmap (s : Idx R) : Localization.Away s.1 →+* FractionRing R :=
  IsLocalization.Away.lift s.1 (g := algebraMap R (FractionRing R))
    (IsLocalization.map_units (FractionRing R) (⟨s.1, mem_nonZeroDivisors_of_ne_zero s.2⟩ : nonZeroDivisors R))

lemma kmap_comp (s : Idx R) : (kmap R s).comp (algebraMap R _) = algebraMap R (FractionRing R) :=
  IsLocalization.Away.lift_comp _ _

noncomputable def cocone : Cocone (F R) where
  pt := CommRingCat.of (FractionRing R)
  ι := { app := fun s => CommRingCat.ofHom (kmap R s)
         naturality := by
           intro s t h
           ext1; apply away_ext
           simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
             CommRingCat.hom_comp, CommRingCat.hom_ofHom, F, RingHom.comp_assoc, amap_comp, kmap_comp] }


def one : Idx R := ⟨1, one_ne_zero⟩

lemma one_le (s : Idx R) : one R ≤ s := one_dvd _

lemma cocone_unit (T : Cocone (F R)) (y : nonZeroDivisors R) :
    IsUnit (((T.ι.app (one R)).hom.comp (algebraMap R (Localization.Away (1 : R)))) y) := by
  let s : Idx R := ⟨y.1, nonZeroDivisors.coe_ne_zero y⟩
  have h := T.w (homOfLE (one_le R s))
  have e : ((T.ι.app (one R)).hom.comp (algebraMap R (Localization.Away (1 : R)))) y =
      (T.ι.app s).hom (algebraMap R (Localization.Away s.1) y) := by
    rw [← h]
    exact congrArg (fun φ => ((T.ι.app s).hom.comp φ) (y : R)) (amap_comp (one_le R s : (1:R) ∣ s.1))
  rw [e]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (y:R)) (y : R)).map (T.ι.app s).hom

noncomputable def coconeIsColimit : IsColimit (cocone R) where
  desc T := CommRingCat.ofHom (IsLocalization.lift (M := nonZeroDivisors R) (S := FractionRing R)
    (cocone_unit R T))
  fac T s := by
    ext1; apply away_ext
    have h := T.w (homOfLE (one_le R s))
    change (IsLocalization.lift (cocone_unit R T)).comp ((kmap R s).comp
      (algebraMap R (Localization.Away s.1))) =
      (T.ι.app s).hom.comp (algebraMap R (Localization.Away s.1))
    rw [kmap_comp, IsLocalization.lift_comp, ← h]
    exact congrArg (fun φ => (T.ι.app s).hom.comp φ) (amap_comp (one_le R s : (1:R) ∣ s.1))
  uniq T m hm := by
    ext1
    have key : ∀ φ ψ : FractionRing R →+* T.pt, φ.comp (algebraMap R _) = ψ.comp (algebraMap R _) →
        φ = ψ := fun φ ψ h => IsLocalization.ringHom_ext (nonZeroDivisors R) h
    refine key m.hom (IsLocalization.lift (cocone_unit R T)) ?_
    rw [IsLocalization.lift_comp, ← hm (one R), ← kmap_comp R (one R)]
    rfl


section PB
universe u
variable {J : Type} [Category.{0} J] (G : J ⥤ Scheme.{u}) {S : Scheme.{u}}
  (b : ∀ j, G.obj j ⟶ S) (hbn : ∀ {j j'} (h : j ⟶ j'), G.map h ≫ b j' = b j) {X : Scheme.{u}} (x : X ⟶ S)

noncomputable def PBD : J ⥤ Scheme.{u} where
  obj j := pullback x (b j)
  map {j j'} h := pullback.map x (b j) x (b j') (𝟙 _) (G.map h) (𝟙 _) (by simp) (by simp [hbn h])
  map_id j := by apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.map, Category.comp_id, pullback.lift_snd_assoc, Functor.map_comp]

variable (c : Cone G) (b' : c.pt ⟶ S) (hb : ∀ j, c.π.app j ≫ b j = b')

noncomputable def PBC : Cone (PBD G b hbn x) where
  pt := pullback x b'
  π := { app := fun j => pullback.map x b' x (b j) (𝟙 _) (c.π.app j) (𝟙 _) (by simp)
           (by simp [hb])
         naturality := by
           intro j j' h
           apply pullback.hom_ext <;> simp only [PBD, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.map, Category.comp_id, pullback.lift_snd_assoc, Functor.const_obj_map, Category.id_comp, Cone.w, Functor.const_obj_obj] }

noncomputable def pfst (j : J) : (PBD G b hbn x).obj j ⟶ X := pullback.fst x (b j)
noncomputable def psnd (j : J) : (PBD G b hbn x).obj j ⟶ G.obj j := pullback.snd x (b j)

lemma pcond (j : J) : pfst G b hbn x j ≫ x = psnd G b hbn x j ≫ b j := pullback.condition

lemma PBC_fst (j : J) : (PBC G b hbn x c b' hb).π.app j ≫ pfst G b hbn x j = pullback.fst x b' :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

lemma PBC_snd (j : J) : (PBC G b hbn x c b' hb).π.app j ≫ psnd G b hbn x j =
    pullback.snd x b' ≫ c.π.app j :=
  pullback.lift_snd _ _ _

lemma PBC_pi_t (j : J) : (PBC G b hbn x c b' hb).π.app j ≫ (pfst G b hbn x j ≫ x) =
    pullback.fst x b' ≫ x :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (PBC_fst G b hbn x c b' hb j))

lemma PBD_fst {j j' : J} (h : j ⟶ j') : (PBD G b hbn x).map h ≫ pfst G b hbn x j' = pfst G b hbn x j :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

lemma PBD_snd {j j' : J} (h : j ⟶ j') : (PBD G b hbn x).map h ≫ psnd G b hbn x j' =
    psnd G b hbn x j ≫ G.map h :=
  pullback.lift_snd _ _ _

lemma PBC_ext {W : Scheme.{u}} {m n : W ⟶ (PBC G b hbn x c b' hb).pt}
    (h1 : m ≫ pullback.fst x b' = n ≫ pullback.fst x b')
    (h2 : m ≫ pullback.snd x b' = n ≫ pullback.snd x b') : m = n := pullback.hom_ext h1 h2

variable [IsCofiltered J] (hc : IsLimit c)

lemma fst_const (T : Cone (PBD G b hbn x)) (j j' : J) :
    T.π.app j ≫ pfst G b hbn x j = T.π.app j' ≫ pfst G b hbn x j' := by
  obtain ⟨k, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs j j'
  rw [← T.w f, ← T.w g, Category.assoc, Category.assoc, PBD_fst, PBD_fst]

noncomputable def sndCone (T : Cone (PBD G b hbn x)) : Cone G where
  pt := T.pt
  π := { app := fun j => T.π.app j ≫ psnd G b hbn x j
         naturality := by
           intro j j' h
           simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
           rw [Category.assoc, ← PBD_snd G b hbn x h, ← Category.assoc, T.w h] }

omit [IsCofiltered J] in
include hb in
lemma lift_cond (T : Cone (PBD G b hbn x)) (j : J) :
    (T.π.app j ≫ pfst G b hbn x j) ≫ x = hc.lift (sndCone G b hbn x T) ≫ b' := by
  rw [← hb j, ← Category.assoc, hc.fac (sndCone G b hbn x T) j, Category.assoc, pcond]
  rfl

noncomputable def lft (T : Cone (PBD G b hbn x)) : T.pt ⟶ pullback x b' :=
  pullback.lift (T.π.app (IsCofiltered.nonempty.some) ≫ pfst G b hbn x _)
    (hc.lift (sndCone G b hbn x T)) (lift_cond G b hbn x c b' hb hc T _)

lemma lft_fst (T : Cone (PBD G b hbn x)) :
    lft G b hbn x c b' hb hc T ≫ pullback.fst x b' =
      T.π.app (IsCofiltered.nonempty.some) ≫ pfst G b hbn x _ := pullback.lift_fst _ _ _

lemma lft_snd (T : Cone (PBD G b hbn x)) :
    lft G b hbn x c b' hb hc T ≫ pullback.snd x b' = hc.lift (sndCone G b hbn x T) :=
  pullback.lift_snd _ _ _

noncomputable def PBCIsLimit : IsLimit (PBC G b hbn x c b' hb) where
  lift T := lft G b hbn x c b' hb hc T
  fac T j := by
    refine pullback.hom_ext ?_ ?_
    · change _ ≫ pfst G b hbn x j = _ ≫ pfst G b hbn x j
      exact (Category.assoc _ _ _).trans ((congrArg (lft G b hbn x c b' hb hc T ≫ ·)
        (PBC_fst G b hbn x c b' hb j)).trans ((lft_fst G b hbn x c b' hb hc T).trans
        (fst_const G b hbn x T _ j)))
    · change _ ≫ psnd G b hbn x j = _ ≫ psnd G b hbn x j
      exact (Category.assoc _ _ _).trans ((congrArg (lft G b hbn x c b' hb hc T ≫ ·)
        (PBC_snd G b hbn x c b' hb j)).trans (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ c.π.app j) (lft_snd G b hbn x c b' hb hc T))).trans
        (hc.fac (sndCone G b hbn x T) j)))
  uniq T m hm := by
    apply PBC_ext
    · refine Eq.trans ?_ (lft_fst G b hbn x c b' hb hc T).symm
      refine Eq.trans ?_ (congrArg (· ≫ pfst G b hbn x _) (hm _))
      exact (congrArg (m ≫ ·) (PBC_fst G b hbn x c b' hb _)).symm.trans (Category.assoc _ _ _).symm
    · refine Eq.trans ?_ (lft_snd G b hbn x c b' hb hc T).symm
      apply hc.hom_ext
      intro j
      refine Eq.trans ?_ (hc.fac (sndCone G b hbn x T) j).symm
      exact ((Category.assoc _ _ _).trans (congrArg (m ≫ ·) (PBC_snd G b hbn x c b' hb j).symm)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ psnd G b hbn x j) (hm j)))

end PB

lemma qc_snd {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) [QuasiCompact f] :
    QuasiCompact (pullback.snd f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback f g) inferInstance
lemma qs_snd {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) [QuasiSeparated f] :
    QuasiSeparated (pullback.snd f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated) (IsPullback.of_hasPullback f g) inferInstance
lemma aff_fst {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) [IsAffineHom g] :
    IsAffineHom (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback f g).flip inferInstance

end OMAAux


open OMAAux in
theorem OMA.solution : type_of% @OMA.S_mo_47195.main := by
  intro R _ _ _ X Y x y hx1 hx2 hx3 hy1 hy2 hy3 K toBase f hf
  let G : (Idx R)ᵒᵖ ⥤ Scheme := (F R).op ⋙ Scheme.Spec
  let b : ∀ j, G.obj j ⟶ Scheme.Spec.obj (Opposite.op (CommRingCat.of R)) := fun j =>
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away j.unop.1)))
  have hbn : ∀ {j j'} (h : j ⟶ j'), G.map h ≫ b j' = b j := by
    intro j j' h
    refine (Spec.map_comp (CommRingCat.ofHom (algebraMap R (Localization.Away j'.unop.1)))
      (CommRingCat.ofHom (amap (leOfHom h.unop)))).symm.trans ?_
    congr 1
    ext1
    exact amap_comp (leOfHom h.unop)
  let c0 : Cone G := Scheme.Spec.mapCone (cocone R).op
  let hc0 : IsLimit c0 := isLimitOfPreserves Scheme.Spec (coconeIsColimit R).op
  let c : Cone G :=
    { pt := Spec (CommRingCat.of K)
      π := { app := fun j => Spec.map (CommRingCat.ofHom (kmap R j.unop))
             naturality := fun j j' h => c0.π.naturality h } }
  let hc : IsLimit c := hc0.ofIsoLimit (Cone.ext (Iso.refl _) (fun j => (Category.id_comp _).symm))
  have hb : ∀ j, c.π.app j ≫ b j = toBase := by
    intro j
    refine (Spec.map_comp (CommRingCat.ofHom (algebraMap R (Localization.Away j.unop.1)))
      (CommRingCat.ofHom (kmap R j.unop))).symm.trans ?_
    congr 1
    ext1
    exact kmap_comp R _
  let D := PBD G b hbn x
  have hbA : ∀ j, IsAffineHom (b j) := fun j =>
    (inferInstance : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away j.unop.1)))))
  have hA : ∀ j, IsAffineHom (pfst G b hbn x j) := fun j => by
    exact @aff_fst _ _ _ x (b j) (hbA j)
  have hGc : ∀ j, CompactSpace (G.obj j) := fun j =>
    (inferInstance : CompactSpace (Spec (CommRingCat.of (Localization.Away j.unop.1))))
  have hGq : ∀ j, QuasiSeparatedSpace (G.obj j) := fun j =>
    (inferInstance : QuasiSeparatedSpace (Spec (CommRingCat.of (Localization.Away j.unop.1))))
  have : ∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h) := fun {i j} h => by
    have h1 : IsAffineHom (D.map h ≫ pfst G b hbn x j) := by
      rw [PBD_fst]; exact hA i
    exact IsAffineHom.of_comp (f := D.map h) (g := pfst G b hbn x j)
  have : ∀ j, CompactSpace (D.obj j) := fun j => by
    have := hGc j
    have h2 : QuasiCompact (pullback.snd x (b j)) := qc_snd x (b j)
    exact @QuasiCompact.compactSpace_of_compactSpace _ _ (pullback.snd x (b j)) h2 (hGc j)
  have : ∀ j, QuasiSeparatedSpace (D.obj j) := fun j => by
    have := hGq j
    have h2 : QuasiSeparated (pullback.snd x (b j)) := qs_snd x (b j)
    exact @quasiSeparatedSpace_of_quasiSeparated _ _ (pullback.snd x (b j)) (hGq j) h2
  let t : D ⟶ (Functor.const _).obj (Scheme.Spec.obj (Opposite.op (CommRingCat.of R))) :=
    { app := fun j => pfst G b hbn x j ≫ x
      naturality := by
        intro j j' h
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        rw [← Category.assoc, PBD_fst] }
  have hcD := PBCIsLimit G b hbn x c toBase hb hc
  have ha : (PBC G b hbn x c toBase hb).π ≫ t =
      (Functor.const _).map ((f ≫ pullback.fst y toBase) ≫ y) := by
    have e : pullback.fst x toBase ≫ x = (f ≫ pullback.fst y toBase) ≫ y := by
      rw [pullback.condition (f := x), Category.assoc, pullback.condition (f := y), ← Category.assoc, hf]
    exact NatTrans.ext (funext fun j => (PBC_pi_t G b hbn x c toBase hb j).trans e)
  obtain ⟨i, g', hg1, hg2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (D := D) (t := t) (f := y) (c := PBC G b hbn x c toBase hb) hcD (f ≫ pullback.fst y toBase) ha
  refine ⟨i.unop.1, i.unop.2, kmap R i.unop, kmap_comp R i.unop, ?_⟩
  intro toBaseOpen toOpen
  have hxc : toBase ≫ 𝟙 _ = toOpen ≫ toBaseOpen := by rw [Category.comp_id]; exact (hb i).symm
  let iX : pullback x toBase ⟶ pullback x toBaseOpen :=
    pullback.map x toBase x toBaseOpen (𝟙 _) toOpen (𝟙 _) (by simp) hxc
  let iY : pullback y toBase ⟶ pullback y toBaseOpen :=
    pullback.map y toBase y toBaseOpen (𝟙 _) toOpen (𝟙 _) (by simp) hxc
  let g'' : pullback x toBaseOpen ⟶ Y := g'
  have hg1' : iX ≫ g'' = f ≫ pullback.fst y toBase := hg1
  have hg : g'' ≫ y = pullback.snd x toBaseOpen ≫ toBaseOpen := by
    have e : g' ≫ y = pullback.fst x (b i) ≫ x := hg2
    exact e.trans pullback.condition
  let g : pullback x toBaseOpen ⟶ pullback y toBaseOpen := pullback.lift g'' (pullback.snd x toBaseOpen) hg
  refine ⟨iX, iY, g, ?_, ?_, ?_, ?_, pullback.lift_snd _ _ _, ?_⟩
  · exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  · exact pullback.lift_snd _ _ _
  · exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  · exact pullback.lift_snd _ _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hg1', Category.assoc]
      congr 1
      exact ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        ← Category.assoc, hf]
