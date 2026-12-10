import OMAStatements.S_mo_487454


open AlgebraicGeometry CategoryTheory Limits Topology
open scoped AffineSpace

namespace OMA.MO487454

noncomputable section

private abbrev q6 (k L : Type) [Field k] [Field L] [Algebra k L] :
    Finset L ⥤ CommRingCat where
  obj s := .of (Algebra.adjoin k (s : Set L))
  map h := CommRingCat.ofHom
    (Subalgebra.inclusion (Algebra.adjoin_mono (leOfHom h))).toRingHom

private abbrev qe (k L : Type) [Field k] [Field L] [Algebra k L] :
    Cocone (q6 k L) where
  pt := .of L
  ι.app s := CommRingCat.ofHom (Algebra.adjoin k (s : Set L)).val.toRingHom
  ι.naturality _ _ _ := by ext x; rfl

private def qt (k L : Type) [Field k] [Field L] [Algebra k L] :
    IsColimit (qe k L) := by
  classical
  haveI : IsFiltered (Finset L) := inferInstance
  haveI := reflectsColimit_of_reflectsIsomorphisms (q6 k L) (forget CommRingCat)
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    exact ⟨{x}, ⟨x, Algebra.subset_adjoin (by simp)⟩, rfl⟩
  · intro i x y hxy
    exact ⟨i, 𝟙 i, congrArg id (Subtype.ext hxy)⟩

private abbrev bases (k L : Type) [Field k] [Field L] [Algebra k L] :
    (Finset L)ᵒᵖ ⥤ Over (Spec (.of k)) where
  obj i := Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap k (Algebra.adjoin k (i.unop : Set L)))))
  map {i j} h := Over.homMk (Spec.map ((q6 k L).map h.unop)) (by
    change Spec.map ((q6 k L).map h.unop) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Algebra.adjoin k (j.unop : Set L)))) = _
    rw [← Spec.map_comp]
    rfl)
  map_comp h h' := by
    ext1
    change Spec.map ((q6 k L).map (h ≫ h').unop) =
      Spec.map ((q6 k L).map h.unop) ≫
        Spec.map ((q6 k L).map h'.unop)
    rw [← Spec.map_comp]
    rfl

private abbrev ql (k L : Type) [Field k] [Field L] [Algebra k L] :
    Cone (bases k L) where
  pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L)))
  π.app i := Over.homMk (Spec.map ((qe k L).ι.app i.unop)) (by
    change Spec.map ((qe k L).ι.app i.unop) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Algebra.adjoin k (i.unop : Set L)))) = _
    rw [← Spec.map_comp]
    rfl)
  π.naturality i j h := by
    ext1
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    exact (Scheme.Spec.mapCone (qe k L).op).w h |>.symm

private def qz (k L : Type) [Field k] [Field L] [Algebra k L] :
    IsLimit (ql k L) := by
  classical
  haveI : IsFiltered (Finset L) := inferInstance
  haveI : IsConnected (Finset L)ᵒᵖ := IsCofiltered.isConnected _
  let h : IsLimit ((Over.forget _).mapCone (ql k L)) :=
    isLimitOfPreserves Scheme.Spec (qt k L).op
  haveI : HasLimit (bases k L ⋙ Over.forget _) := ⟨⟨_, h⟩⟩
  haveI : HasLimit (bases k L) := hasLimit_of_created _ (Over.forget _)
  haveI := reflectsLimit_of_reflectsIsomorphisms (bases k L) (Over.forget _)
  exact isLimitOfReflects (Over.forget _) h

section Families

variable {I : Type} [SmallCategory I] {S X Y : Scheme.{0}} (D : I ⥤ Over S)
variable (f : X ⟶ S) (c : Cone D)

private abbrev q1 := D ⋙ Over.pullback f ⋙ Over.forget X
private abbrev q0 : Cone (q1 D f) :=
  (Over.forget X).mapCone ((Over.pullback f).mapCone c)

private def qn [IsCofiltered I] (hc : IsLimit c) :
    IsLimit (q0 D f c) :=
  haveI : IsConnected I := IsCofiltered.isConnected I
  isLimitOfPreserves (Over.forget X) (isLimitOfPreserves (Over.pullback f) hc)

private abbrev q4 (i : I) :
    (q1 D f).obj i ⟶ (D.obj i).left :=
  pullback.fst (D.obj i).hom f

private abbrev q3 (i : I) :
    (q1 D f).obj i ⟶ X :=
  pullback.snd (D.obj i).hom f

private abbrev q2 :
    (q0 D f c).pt ⟶ c.pt.left := pullback.fst c.pt.hom f

private abbrev qk :
    (q0 D f c).pt ⟶ X := pullback.snd c.pt.hom f

@[simp] private lemma q9 {i j : I} (m : i ⟶ j) :
    (q1 D f).map m ≫ q4 D f j = q4 D f i ≫ (D.map m).left := by
  exact pullback.lift_fst _ _ _

@[simp] private lemma q5 {i j : I} (m : i ⟶ j) :
    (q1 D f).map m ≫ q3 D f j = q3 D f i := by
  exact pullback.lift_snd _ _ _

@[simp] private lemma family_π_toBase (i : I) :
    (q0 D f c).π.app i ≫ q4 D f i =
      q2 D f c ≫ (c.π.app i).left := by
  exact pullback.lift_fst _ _ _

@[simp] private lemma family_π_toFixed (i : I) :
    (q0 D f c).π.app i ≫ q3 D f i = qk D f c := by
  exact pullback.lift_snd _ _ _

private lemma q8 (i : I) :
    q4 D f i ≫ (D.obj i).hom = q3 D f i ≫ f :=
  pullback.condition

private lemma qh :
    q2 D f c ≫ c.pt.hom = qk D f c ≫ f :=
  pullback.condition

private lemma qc {i j : I} (m : i ⟶ j) :
    IsPullback ((q1 D f).map m) (q4 D f i) (q4 D f j) (D.map m).left := by
  refine (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback (D.obj j).hom f).flip
    (q9 D f m)).mp ?_
  change IsPullback ((q1 D f).map m ≫ q3 D f j) (q4 D f i) f
    ((D.map m).left ≫ (D.obj j).hom)
  rw [q5 D f m, Over.w]
  exact (IsPullback.of_hasPullback (D.obj i).hom f).flip

private lemma qd [∀ {i j : I} (m : i ⟶ j), IsAffineHom (D.map m).left]
    {i j : I} (m : i ⟶ j) : IsAffineHom ((q1 D f).map m) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (qc D f m).flip
    inferInstance

private abbrev qj :
    q1 D f ⟶ (Functor.const I).obj S where
  app i := q3 D f i ≫ f
  naturality i j m := by
    change (q1 D f).map m ≫ q3 D f j ≫ f = q3 D f i ≫ f ≫ 𝟙 _
    rw [← Category.assoc, q5 D f m, Category.comp_id]

private lemma qf {W : Scheme.{0}} {i : I}
    {a b : W ⟶ (q1 D f).obj i}
    (h₁ : a ≫ q4 D f i = b ≫ q4 D f i)
    (h₂ : a ≫ q3 D f i = b ≫ q3 D f i) : a = b :=
  pullback.hom_ext h₁ h₂

variable (g : Y ⟶ S)

private abbrev qr {i : I} (a : (q1 D f).obj i ⟶ Y)
    (ha : a ≫ g = q3 D f i ≫ f) :
    (q1 D f).obj i ⟶ (q1 D g).obj i :=
  pullback.lift (q4 D f i) a ((pullback.condition (f := (D.obj i).hom) (g := f)).trans ha.symm)

@[simp] private lemma qi {i : I} (a : (q1 D f).obj i ⟶ Y)
    (ha : a ≫ g = q3 D f i ≫ f) :
    qr D f g a ha ≫ q4 D g i = q4 D f i := pullback.lift_fst _ _ _

@[simp] private lemma qg {i : I} (a : (q1 D f).obj i ⟶ Y)
    (ha : a ≫ g = q3 D f i ≫ f) :
    qr D f g a ha ≫ q3 D g i = a := pullback.lift_snd _ _ _

end Families

section Descent

variable {I : Type} [SmallCategory I] [IsCofiltered I] {S X Y : Scheme.{0}} (D : I ⥤ Over S)
variable [∀ {i j : I} (m : i ⟶ j), IsAffineHom (D.map m).left]
variable (f : X ⟶ S) (g : Y ⟶ S) (c : Cone D) (hc : IsLimit c)

include hc in
private lemma qy [LocallyOfFinitePresentation g]
    [∀ i, CompactSpace ((q1 D f).obj i)]
    [∀ i, QuasiSeparatedSpace ((q1 D f).obj i)]
    (a : (q0 D f c).pt ⟶ (q0 D g c).pt)
    (ha : a ≫ q2 D g c = q2 D f c) :
    ∃ (i : I) (a' : (q1 D f).obj i ⟶ Y),
      (q0 D f c).π.app i ≫ a' = a ≫ qk D g c ∧
      a' ≫ g = q3 D f i ≫ f := by
  have {i j : I} (m : i ⟶ j) : IsAffineHom ((q1 D f).map m) :=
    qd D f m
  apply Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (q1 D f) (qj D f) g (q0 D f c) (qn D f c hc)
  apply NatTrans.ext
  funext i
  change (q0 D f c).π.app i ≫ q3 D f i ≫ f =
    (a ≫ qk D g c) ≫ g
  rw [← Category.assoc, family_π_toFixed, Category.assoc, ← qh D g c,
    ← Category.assoc, ha, qh D f c]

include hc in
private lemma qu [LocallyOfFiniteType g]
    [∀ i, CompactSpace ((q1 D f).obj i)]
    {i : I} (a b : (q1 D f).obj i ⟶ (q1 D g).obj i)
    (ha : a ≫ q4 D g i = q4 D f i) (hb : b ≫ q4 D g i = q4 D f i)
    (e : (q0 D f c).π.app i ≫ a = (q0 D f c).π.app i ≫ b) :
    ∃ (j : I) (m : j ⟶ i), (q1 D f).map m ≫ a = (q1 D f).map m ≫ b := by
  have {i j : I} (m : i ⟶ j) : IsAffineHom ((q1 D f).map m) :=
    qd D f m
  have hover (a : (q1 D f).obj i ⟶ (q1 D g).obj i)
      (ha : a ≫ q4 D g i = q4 D f i) :
      (qj D f).app i = (a ≫ q3 D g i) ≫ g := by
    change q3 D f i ≫ f = (a ≫ q3 D g i) ≫ g
    rw [Category.assoc, ← q8 D g, ← Category.assoc, ha, q8 D f]
  obtain ⟨j, m, hm⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (q1 D f) (qj D f) g (q0 D f c) (qn D f c hc)
    (a ≫ q3 D g i) (b ≫ q3 D g i) (hover a ha) (hover b hb)
    (by simpa only [Category.assoc] using congrArg (· ≫ q3 D g i) e)
  refine ⟨j, m, qf D g ?_ ?_⟩
  · simp only [Category.assoc, ha, hb]
  · simpa only [Category.assoc] using hm

set_option maxHeartbeats 800000 in
include hc in
private lemma qx [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g]
    [∀ i, CompactSpace ((q1 D f).obj i)] [∀ i, QuasiSeparatedSpace ((q1 D f).obj i)]
    [∀ i, CompactSpace ((q1 D g).obj i)] [∀ i, QuasiSeparatedSpace ((q1 D g).obj i)]
    (e : (q0 D f c).pt ≅ (q0 D g c).pt)
    (he : e.hom ≫ q2 D g c = q2 D f c) :
    ∃ (i : I) (e' : (q1 D f).obj i ≅ (q1 D g).obj i),
      e'.hom ≫ q4 D g i = q4 D f i := by
  have he' : e.inv ≫ q2 D f c = q2 D g c := by
    rw [← he, Iso.inv_hom_id_assoc]
  obtain ⟨i, a, ha, hao⟩ := qy D f g c hc e.hom he
  obtain ⟨j, b, hb, hbo⟩ := qy D g f c hc e.inv he'
  let k := IsCofiltered.min i j
  let mi : k ⟶ i := IsCofiltered.minToLeft i j
  let mj : k ⟶ j := IsCofiltered.minToRight i j
  let aₖ := qr D f g ((q1 D f).map mi ≫ a) (by
    rw [Category.assoc, hao, ← Category.assoc, q5])
  let bₖ := qr D g f ((q1 D g).map mj ≫ b) (by
    rw [Category.assoc, hbo, ← Category.assoc, q5])
  have haoₖ : aₖ ≫ q4 D g k = q4 D f k := qi ..
  have hboₖ : bₖ ≫ q4 D f k = q4 D g k := qi ..
  have hafₖ : aₖ ≫ q3 D g k = (q1 D f).map mi ≫ a := qg ..
  have hbfₖ : bₖ ≫ q3 D f k = (q1 D g).map mj ≫ b := qg ..
  have haₖ : (q0 D f c).π.app k ≫ aₖ = e.hom ≫ (q0 D g c).π.app k := by
    apply qf D g
    · simp only [Category.assoc, haoₖ, family_π_toBase]
      rw [← Category.assoc, he]
    · simp only [Category.assoc, hafₖ, family_π_toFixed]
      rw [← Category.assoc, Cone.w, ha]
  have hbₖ : (q0 D g c).π.app k ≫ bₖ = e.inv ≫ (q0 D f c).π.app k := by
    apply qf D f
    · simp only [Category.assoc, hboₖ, family_π_toBase]
      rw [← Category.assoc, he']
    · simp only [Category.assoc, hbfₖ, family_π_toFixed]
      rw [← Category.assoc, Cone.w, hb]
  obtain ⟨l, ml, hl⟩ := qu D f f c hc (aₖ ≫ bₖ) (𝟙 _)
    (by simp only [Category.assoc, hboₖ, haoₖ]) (Category.id_comp _)
    (by
      rw [← Category.assoc, haₖ, Category.assoc, hbₖ, Iso.hom_inv_id_assoc, Category.comp_id])
  obtain ⟨r, mr, hr⟩ := qu D g g c hc (bₖ ≫ aₖ) (𝟙 _)
    (by simp only [Category.assoc, hboₖ, haoₖ]) (Category.id_comp _)
    (by
      rw [← Category.assoc, hbₖ, Category.assoc, haₖ, Iso.inv_hom_id_assoc, Category.comp_id])
  obtain ⟨s, sl, sr, hs⟩ := IsCofiltered.cospan ml mr
  let m : s ⟶ k := sl ≫ ml
  have hlf : (q1 D f).map m ≫ aₖ ≫ bₖ = (q1 D f).map m := by
    simpa [m, Category.assoc] using congrArg ((q1 D f).map sl ≫ ·) hl
  have hrg : (q1 D g).map m ≫ bₖ ≫ aₖ = (q1 D g).map m := by
    simpa [m, hs, Category.assoc] using congrArg ((q1 D g).map sr ≫ ·) hr
  let aₛ := qr D f g ((q1 D f).map m ≫ aₖ ≫ q3 D g k) (by
    simp only [Category.assoc]
    rw [← q8 D g, ← Category.assoc aₖ, haoₖ, ← Category.assoc,
      q9, Category.assoc, Over.w, q8 D f])
  let bₛ := qr D g f ((q1 D g).map m ≫ bₖ ≫ q3 D f k) (by
    simp only [Category.assoc]
    rw [← q8 D f, ← Category.assoc bₖ, hboₖ, ← Category.assoc,
      q9, Category.assoc, Over.w, q8 D g])
  have haoₛ : aₛ ≫ q4 D g s = q4 D f s := qi ..
  have hboₛ : bₛ ≫ q4 D f s = q4 D g s := qi ..
  have hafₛ : aₛ ≫ q3 D g s = (q1 D f).map m ≫ aₖ ≫ q3 D g k :=
    qg ..
  have hbfₛ : bₛ ≫ q3 D f s = (q1 D g).map m ≫ bₖ ≫ q3 D f k :=
    qg ..
  have hₐ : aₛ ≫ (q1 D g).map m = (q1 D f).map m ≫ aₖ := by
    apply qf D g
    · simp only [Category.assoc, q9, haoₖ, reassoc_of% haoₛ]
    · simp only [Category.assoc, q5, hafₛ]
  have hᵦ : bₛ ≫ (q1 D f).map m = (q1 D g).map m ≫ bₖ := by
    apply qf D f
    · simp only [Category.assoc, q9, hboₖ, reassoc_of% hboₛ]
    · simp only [Category.assoc, q5, hbfₛ]
  refine ⟨s, ⟨aₛ, bₛ, ?_, ?_⟩, haoₛ⟩
  · apply (qc D f m).hom_ext
    · rw [Category.assoc, hᵦ, ← Category.assoc, hₐ, Category.assoc, hlf, Category.id_comp]
    · simp only [Category.assoc, hboₛ, haoₛ, Category.id_comp]
  · apply (qc D g m).hom_ext
    · rw [Category.assoc, hₐ, ← Category.assoc, hᵦ, Category.assoc, hrg, Category.id_comp]
    · simp only [Category.assoc, haoₛ, hboₛ, Category.id_comp]

end Descent

section Geometry

variable {I : Type} [SmallCategory I] {S X : Scheme.{0}} (D : I ⥤ Over S)
variable (f : X ⟶ S) (c : Cone D)

private lemma family_π_isPullback (i : I) :
    IsPullback ((q0 D f c).π.app i) (q2 D f c)
      (q4 D f i) (c.π.app i).left := by
  refine (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback (D.obj i).hom f).flip
    (family_π_toBase D f c i)).mp ?_
  change IsPullback ((q0 D f c).π.app i ≫ q3 D f i) (q2 D f c)
    f ((c.π.app i).left ≫ (D.obj i).hom)
  rw [family_π_toFixed D f c i, Over.w]
  exact (IsPullback.of_hasPullback c.pt.hom f).flip

private lemma q7 (i : I) (U : ((q1 D f).obj i).Opens) :
    IsPullback ((q0 D f c).π.app i ∣_ U)
      (((q0 D f c).π.app i ⁻¹ᵁ U).ι ≫ q2 D f c)
      (U.ι ≫ q4 D f i) (c.π.app i).left :=
  (isPullback_morphismRestrict _ U).paste_vert (family_π_isPullback D f c i)

private lemma qs {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
    [IsAffine X] [Nonempty X] [LocallyOfFiniteType f] :
    ∃ x : Spec (.of k) ⟶ X, x ≫ f = 𝟙 _ := by
  obtain ⟨p, hp : Spec.map p = X.isoSpec.inv ≫ f⟩ :=
    Spec.homEquiv.symm.surjective (X.isoSpec.inv ≫ f)
  let R := Γ(X, ⊤)
  let : Algebra k R := p.hom.toAlgebra
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp
    ⟨X.isoSpec.hom (Classical.arbitrary X)⟩
  have : LocallyOfFiniteType (Spec.map p) := hp ▸ inferInstance
  have : Algebra.FiniteType k R := HasRingHomProperty.Spec_iff.mp
    (show LocallyOfFiniteType (Spec.map p) from inferInstance)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (α := R)
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType k (R ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M) Ideal.Quotient.mk_surjective
  have : Module.Finite k (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ M)
  let q : R ⧸ M →ₐ[k] k := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom (q.toRingHom.comp (Ideal.Quotient.mk M))) ≫
    X.isoSpec.inv, ?_⟩
  rw [Category.assoc, ← hp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext q.commutes)

private lemma qp {B W : Scheme.{0}} (p : B ⟶ S)
    (U : (pullback p f).Opens) (t : S ⟶ B) (ht : t ≫ p = 𝟙 S)
    (u : W ⟶ U.toScheme) (w : W ⟶ S)
    (h : IsPullback u w (U.ι ≫ pullback.fst p f) t) :
    IsOpenImmersion (u ≫ U.ι ≫ pullback.snd p f) ∧
      (u ≫ U.ι ≫ pullback.snd p f) ≫ f = w := by
  let a := u ≫ U.ι ≫ pullback.snd p f
  have ha : a ≫ f = w := by
    simp only [a, Category.assoc]
    rw [← pullback.condition, ← Category.assoc U.ι, ← Category.assoc u, h.w,
      Category.assoc, ht, Category.comp_id]
  let l : X ⟶ pullback p f :=
    pullback.lift (f ≫ t) (𝟙 _) (by simp [Category.assoc, ht])
  have hl : IsPullback l f (pullback.fst p f) t := by
    refine (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback p f).flip
      (pullback.lift_fst _ _ _)).mp ?_
    simpa only [l, pullback.lift_snd, ht] using (IsPullback.of_id_fst (f := f))
  have he : u ≫ U.ι = a ≫ l := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, hl.w, ← reassoc_of% ha] using h.w
    · have hls : l ≫ pullback.snd p f = 𝟙 X := pullback.lift_snd _ _ _
      change a = (a ≫ l) ≫ pullback.snd p f
      rw [Category.assoc, hls, Category.comp_id]
  have h' := (IsPullback.paste_vert_iff hl he).mp (by simpa only [ha] using h)
  exact ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback h' inferInstance, ha⟩

private lemma qm {S X Y W : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] [Nonempty W]
    (f : X ⟶ S) (g : Y ⟶ S) (a : W ⟶ X) (b : W ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] (h : a ≫ f = b ≫ g) :
    Scheme.BirationalOver f g := by
  have dominant {Z : Scheme.{0}} [IsIntegral Z] (i : W ⟶ Z) [IsOpenImmersion i] :
      IsDominant i := by
    refine ⟨IsOpen.dense ?_ (Set.range_nonempty i)⟩
    rw [← Set.image_univ]
    exact i.isOpenEmbedding.isOpenMap _ isOpen_univ
  have : IsDominant a := dominant a
  have : IsDominant b := dominant b
  exact (a.birationalOver f _ rfl).symm.trans (b.birationalOver g _ h.symm)

end Geometry

private lemma qw {B X Y : Scheme.{0}} [Nonempty Y]
    (f : X ⟶ B) (g : Y ⟶ B) (h : Scheme.BirationalOver f g) :
    ∃ (U : X.Opens) (V : Y.Opens) (e : U.toScheme ≅ V.toScheme),
      IsAffineOpen U ∧ IsAffineOpen V ∧ Nonempty U ∧
        e.hom ≫ V.ι ≫ g = U.ι ≫ f := by
  let q := h.partialIso
  obtain ⟨y, hy⟩ := q.dense_target.nonempty
  let x : q.source.toScheme := q.iso.inv ⟨y, hy⟩
  obtain ⟨_, ⟨O : q.source.toScheme.Opens, hO, rfl⟩, hx, _⟩ :=
    q.source.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
  let a := q.source.ι
  let b := q.iso.hom ≫ q.target.ι
  have hq : b ≫ g = a ≫ f := by
    simpa only [b, a, Category.assoc] using h.partialIso_isOver
  refine ⟨a ''ᵁ O, b ''ᵁ O, (a.isoImage O).symm ≪≫ b.isoImage O,
    hO.image_of_isOpenImmersion a, hO.image_of_isOpenImmersion b,
    ⟨⟨a x, ⟨x, hx, rfl⟩⟩⟩, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Scheme.Hom.isoImage_hom_ι_assoc]
  rw [hq, Scheme.Hom.isoImage_inv_ι_assoc]

private lemma qq (k L : Type) [Field k] [Field L] [Algebra k L]
    (i : (Finset L)ᵒᵖ) : LocallyOfFiniteType ((bases k L).obj i).hom :=
  HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.adjoin_of_finite i.unop.finite_toSet))

set_option maxHeartbeats 1600000 in
private lemma qv {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    [Nonempty (q0 (bases k L) g (ql k L)).pt]
    (h : Scheme.BirationalOver (q2 (bases k L) f (ql k L))
      (q2 (bases k L) g (ql k L))) :
    Scheme.BirationalOver f g := by
  classical
  let S := Spec (.of k)
  let D := bases k L
  let c := ql k L
  let hc := qz k L
  have (i : _) : IsAffine (D.obj i).left := inferInstanceAs (IsAffine (Spec _))
  have {i j : _} (m : i ⟶ j) : IsAffineHom (D.map m).left := isAffineHom_of_isAffine _
  have (i : _) : LocallyOfFiniteType (D.obj i).hom := qq k L i
  have (i : _) : IsLocallyNoetherian (D.obj i).left :=
    LocallyOfFiniteType.isLocallyNoetherian (D.obj i).hom
  have (i : _) : LocallyOfFiniteType (q4 D f i) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (D.obj i).hom f).flip ‹LocallyOfFiniteType f›
  have (i : _) : LocallyOfFiniteType (q4 D g i) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (D.obj i).hom g).flip ‹LocallyOfFiniteType g›
  have (i : _) : IsLocallyNoetherian ((q1 D f).obj i) :=
    LocallyOfFiniteType.isLocallyNoetherian (q4 D f i)
  have (i : _) : IsLocallyNoetherian ((q1 D g).obj i) :=
    LocallyOfFiniteType.isLocallyNoetherian (q4 D g i)
  have {i j : _} (m : i ⟶ j) : IsAffineHom ((q1 D f).map m) := qd D f m
  have {i j : _} (m : i ⟶ j) : IsAffineHom ((q1 D g).map m) := qd D g m
  obtain ⟨Uₗ, Vₗ, e, hUₗ, hVₗ, hn, he⟩ := qw
    (q2 D f c) (q2 D g c) h
  obtain ⟨ix, U₀, hU₀, hx⟩ := exists_isAffineOpen_preimage_eq
    (q1 D f) _ (qn D f c hc) Uₗ hUₗ
  obtain ⟨iy, V₀, hV₀, hy⟩ := exists_isAffineOpen_preimage_eq
    (q1 D g) _ (qn D g c hc) Vₗ hVₗ
  let i := IsCofiltered.min ix iy
  let mx : i ⟶ ix := IsCofiltered.minToLeft ix iy
  let my : i ⟶ iy := IsCofiltered.minToRight ix iy
  let U := (q1 D f).map mx ⁻¹ᵁ U₀
  let V := (q1 D g).map my ⁻¹ᵁ V₀
  have hU : IsAffineOpen U := hU₀.preimage _
  have hV : IsAffineOpen V := hV₀.preimage _
  have eqU : (q0 D f c).π.app i ⁻¹ᵁ U = Uₗ := by
    rw [show U = (q1 D f).map mx ⁻¹ᵁ U₀ from rfl, ← Scheme.Hom.comp_preimage, Cone.w, hx]
  have eqV : (q0 D g c).π.app i ⁻¹ᵁ V = Vₗ := by
    rw [show V = (q1 D g).map my ⁻¹ᵁ V₀ from rfl, ← Scheme.Hom.comp_preimage, Cone.w, hy]
  let D' : Over i ⥤ Over (D.obj i).left := Over.post (X := i) (D ⋙ Over.forget S)
  let c' : Cone D' := (Over.conePost (D ⋙ Over.forget S) i).obj ((Over.forget S).mapCone c)
  have hc' : IsLimit c' := Over.isLimitConePost i (isLimitOfPreserves (Over.forget S) hc)
  let u := U.ι ≫ q4 D f i
  let v := V.ι ≫ q4 D g i
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : LocallyOfFinitePresentation (q4 D f i) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation (q4 D g i) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation u := locallyOfFinitePresentation_comp _ _
  have : LocallyOfFinitePresentation v := locallyOfFinitePresentation_comp _ _
  have affineStage (j : Over i) : IsAffine (D'.obj j).left := ‹∀ i, IsAffine (D.obj i).left› j.left
  have {j j' : Over i} (m : j ⟶ j') : IsAffineHom (D'.map m).left := isAffineHom_of_isAffine _
  have (j : Over i) : IsAffine ((q1 D' u).obj j) := by
    have hproj : IsAffineHom (pullback.fst (D'.obj j).hom u) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (D'.obj j).hom u).flip (isAffineHom_of_isAffine u)
    exact @isAffine_of_isAffineHom _ _ (pullback.fst (D'.obj j).hom u) hproj (affineStage j)
  have (j : Over i) : IsAffine ((q1 D' v).obj j) := by
    have hproj : IsAffineHom (pullback.fst (D'.obj j).hom v) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (D'.obj j).hom v).flip (isAffineHom_of_isAffine v)
    exact @isAffine_of_isAffineHom _ _ (pullback.fst (D'.obj j).hom v) hproj (affineStage j)
  let eu : _ ≅ (q0 D' u c').pt := (q7 D f c i U).flip.isoPullback
  let ev : _ ≅ (q0 D' v c').pt := (q7 D g c i V).flip.isoPullback
  let alpha := (q0 D f c).pt.isoOfEq eqU
  let beta := (q0 D g c).pt.isoOfEq eqV
  let E : (q0 D' u c').pt ≅ (q0 D' v c').pt :=
    eu.symm ≪≫ alpha ≪≫ e ≪≫ beta.symm ≪≫ ev
  have euf : eu.hom ≫ q2 D' u c' =
      ((q0 D f c).π.app i ⁻¹ᵁ U).ι ≫ q2 D f c :=
    (q7 D f c i U).flip.isoPullback_hom_fst
  have evf : ev.hom ≫ q2 D' v c' =
      ((q0 D g c).π.app i ⁻¹ᵁ V).ι ≫ q2 D g c :=
    (q7 D g c i V).flip.isoPullback_hom_fst
  have alphai : alpha.hom ≫ Uₗ.ι = ((q0 D f c).π.app i ⁻¹ᵁ U).ι :=
    Scheme.isoOfEq_hom_ι _ eqU
  have betai : beta.inv ≫ ((q0 D g c).π.app i ⁻¹ᵁ V).ι = Vₗ.ι :=
    Scheme.isoOfEq_inv_ι _ eqV
  have Eover : E.hom ≫ q2 D' v c' = q2 D' u c' := by
    rw [← cancel_epi eu.hom]
    simp only [E, Iso.trans_hom, Iso.symm_hom, Category.assoc, evf, euf, Iso.hom_inv_id_assoc]
    have hleft := (Category.assoc beta.inv _ (q2 D g c)).symm.trans
      (congrArg (· ≫ q2 D g c) betai)
    have hright := (Category.assoc alpha.hom _ (q2 D f c)).symm.trans
      (congrArg (· ≫ q2 D f c) alphai)
    exact (congrArg (alpha.hom ≫ e.hom ≫ ·) hleft).trans
      ((congrArg (alpha.hom ≫ ·) he).trans hright)
  obtain ⟨j, ej, hej⟩ := qx D' u v c' hc' E Eover
  have hn' : Nonempty ((q1 D' u).obj j) :=
    ⟨(q0 D' u c').π.app j (eu.hom (alpha.inv (Classical.arbitrary Uₗ)))⟩
  let p : (D'.obj j).left ⟶ S := (D.obj j.left).hom
  let d := (D'.obj j).hom
  let uj := q4 D' u j
  let vj := q4 D' v j
  have hTypeOpen : LocallyOfFiniteType uj :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback d u).flip (show LocallyOfFiniteType u from inferInstance)
  have hTypeBase : LocallyOfFiniteType p := qq k L j.left
  have : LocallyOfFiniteType (uj ≫ p) :=
    @locallyOfFiniteType_comp _ _ _ uj p hTypeOpen hTypeBase
  obtain ⟨z, hz⟩ := qs (uj ≫ p)
  let t := z ≫ uj
  have hd : d ≫ (D.obj i).hom = p := Over.w (D.map j.hom)
  have ht : (t ≫ d) ≫ (D.obj i).hom = 𝟙 S := by
    rw [Category.assoc, hd]
    exact hz
  let W := pullback t uj
  let w : W ⟶ S := pullback.fst t uj
  let a : W ⟶ (q1 D' u).obj j := pullback.snd t uj
  have hW : Nonempty W :=
    ⟨pullback.lift (𝟙 S) z (Category.id_comp t) (Classical.arbitrary S)⟩
  have pa : IsPullback a w uj t := (IsPullback.of_hasPullback t uj).flip
  have pab : IsPullback ej.hom uj vj (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa only [Category.comp_id] using hej⟩
  have qa : IsPullback (a ≫ q3 D' u j) w u (t ≫ d) :=
    pa.paste_horiz (IsPullback.of_hasPullback d u).flip
  have qb : IsPullback ((a ≫ ej.hom) ≫ q3 D' v j) w v (t ≫ d) := by
    simpa only [Category.comp_id] using
      (pa.paste_horiz pab).paste_horiz (IsPullback.of_hasPullback d v).flip
  obtain ⟨ha, haover⟩ := qp f (D.obj i).hom U (t ≫ d) ht _ w qa
  obtain ⟨hb, hbover⟩ := qp g (D.obj i).hom V (t ≫ d) ht _ w qb
  exact qm f g _ _ (haover.trans hbover.symm)

private lemma qo {S X Y : Scheme.{0}}
    (f : X ⟶ S) (g : Y ⟶ S) (e : X ≅ Y) (he : e.hom ≫ g = f) :
    Scheme.BirationalOver f g := by
  refine ⟨.ofIso e, ?_⟩
  change (X.topIso ≪≫ e ≪≫ Y.topIso.symm).hom ≫ (⊤ : Y.Opens).ι ≫ g =
    (⊤ : X.Opens).ι ≫ f
  have htop : Y.topIso.inv ≫ (⊤ : Y.Opens).ι = 𝟙 Y := Y.topIso.inv_hom_id
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% htop,
    he, Scheme.topIso_hom]

set_option maxHeartbeats 800000 in
private lemma question {X : Scheme.{0}}
    (f : X ⟶ Spec (.of (AlgebraicClosure ℚ))) [IsIntegral X] [LocallyOfFiniteType f]
    (j : AlgebraicClosure ℚ →+* ℂ) (n : ℕ)
    (h : Scheme.BirationalOver (pullback.snd f (Spec.map (CommRingCat.ofHom j)))
      (𝔸(Fin n; Spec (.of ℂ)) ↘ Spec (.of ℂ))) :
    Scheme.BirationalOver f (𝔸(Fin n; Spec (.of (AlgebraicClosure ℚ))) ↘
      Spec (.of (AlgebraicClosure ℚ))) := by
  let k := AlgebraicClosure ℚ
  let : Algebra k ℂ := j.toAlgebra
  let p := Spec.map (CommRingCat.ofHom j)
  let Y := 𝔸(Fin n; Spec (.of k))
  let g : Y ⟶ Spec (.of k) := Y ↘ Spec (.of k)
  let gC := 𝔸(Fin n; Spec (.of ℂ)) ↘ Spec (.of ℂ)
  let ey := (AffineSpace.isPullback_map (n := Fin n) p).flip.isoPullback
  let ex := pullbackSymmetry p f
  have hX : Scheme.BirationalOver (pullback.fst p f) (pullback.snd f p) :=
    qo _ _ ex (pullbackSymmetry_hom_comp_snd p f)
  have hY : Scheme.BirationalOver gC (pullback.fst p g) :=
    qo _ _ ey ((AffineSpace.isPullback_map (n := Fin n) p).flip.isoPullback_hom_fst)
  have : Nonempty (q0 (bases k ℂ) g (ql k ℂ)).pt :=
    ⟨ey.hom (Classical.arbitrary 𝔸(Fin n; Spec (.of ℂ)))⟩
  exact qv (k := k) (L := ℂ) f g (hX.trans h |>.trans hY)

end

end OMA.MO487454

theorem OMA.solution : type_of% @OMA.S_mo_487454.main := by
  intro X f _ _ _ _ j h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, OMA.MO487454.question f j n hn⟩
