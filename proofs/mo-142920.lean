import OMAStatements.S_mo_142920
import Mathlib
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry
namespace OMA.P_mo_142920

noncomputable section

universe u

private abbrev q0 {S : Scheme.{u}} (U : S.Opens) : Over S :=
  Over.mk (coprod.desc (𝟙 S) U.ι)

private def label {S : Scheme.{u}} {U : S.Opens} (x : (q0 U).left) : Bool :=
  ((coprodMk S U.toScheme).symm x).elim (fun _ => false) (fun _ => true)

private theorem qb {S : Scheme.{u}} {U : S.Opens} (x : S) :
    label (U := U) ((coprod.inl : S ⟶ (q0 U).left) x) = false := by
  unfold label
  rw [← coprodMk_inl, Homeomorph.symm_apply_apply] <;> rfl

private theorem qf {S : Scheme.{u}} {U : S.Opens} (x : U.toScheme) :
    label (U := U) ((coprod.inr : U.toScheme ⟶ (q0 U).left) x) = true := by
  unfold label
  rw [← coprodMk_inr, Homeomorph.symm_apply_apply] <;> rfl

private theorem qg {S : Scheme.{u}} {U : S.Opens} :
    Continuous (label (U := U)) := by
  exact (continuous_const.sumElim continuous_const).comp (coprodMk S U.toScheme).symm.continuous

private theorem qp {S : Scheme.{u}} {U : S.Opens} {x : (q0 U).left}
    (hx : label (U := U) x = true) : (q0 U).hom x ∈ U := by
  obtain ⟨p | p, rfl⟩ := (coprodMk S U.toScheme).surjective x
  · simp [qb] at hx
  · rw [coprodMk_inr]
    have he : (q0 U).hom ((coprod.inr : U.toScheme ⟶ (q0 U).left) p) = U.ι p :=
      congrArg (fun f : U.toScheme ⟶ S => f p) (coprod.inr_desc (𝟙 S) U.ι)
    rw [he]
    exact p.property

private def q3 {T : Scheme.{u}} (χ : T → Bool) (hχ : Continuous χ) (b : Bool) : T.Opens :=
  ⟨χ ⁻¹' {b}, (isOpen_discrete {b}).preimage hχ⟩

private def q9 {T : Scheme.{u}} (χ : T → Bool) (hχ : Continuous χ) :
    IsColimit (BinaryCofan.mk (q3 χ hχ false).ι (q3 χ hχ true).ι) :=
  (nonempty_isColimit_binaryCofanMk_of_isCompl _ _ (by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    constructor
    · rw [disjoint_iff]
      ext x
      cases h : χ x <;> simp [q3, h]
    · rw [codisjoint_iff]
      ext x
      cases h : χ x <;> simp [q3, h])).some

private def qv {S : Scheme.{u}} {U : S.Opens} (T : Over S)
    (χ : T.left → Bool) (hχ : Continuous χ) (hU : ∀ x, χ x = true → T.hom x ∈ U) :
    { f : T ⟶ q0 U // ∀ x, label (U := U) (f.left x) = χ x } := by
  let A := q3 χ hχ false
  let B := q3 χ hχ true
  let b : B.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (B.ι ≫ T.hom) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨T.hom (B.ι x), hU (B.ι x) x.property⟩, rfl⟩)
  let fA : A.toScheme ⟶ (q0 U).left := A.ι ≫ T.hom ≫ coprod.inl
  let fB : B.toScheme ⟶ (q0 U).left := b ≫ coprod.inr
  let d : BinaryCofan A.toScheme B.toScheme := BinaryCofan.mk fA fB
  let e : T.left ⟶ (q0 U).left := (q9 χ hχ).desc d
  have hl : A.ι ≫ e = fA := (q9 χ hχ).fac d ⟨WalkingPair.left⟩
  have hr : B.ι ≫ e = fB := (q9 χ hχ).fac d ⟨WalkingPair.right⟩
  refine ⟨Over.homMk e ?_, ?_⟩
  · apply BinaryCofan.IsColimit.hom_ext (q9 χ hχ)
    · change A.ι ≫ (e ≫ (q0 U).hom) = A.ι ≫ T.hom
      rw [← Category.assoc, hl]
      have hA : (coprod.inl : S ⟶ (q0 U).left) ≫ (q0 U).hom = 𝟙 S :=
        coprod.inl_desc (𝟙 S) U.ι
      simp only [fA, Category.assoc, hA, Category.comp_id]
    · change B.ι ≫ (e ≫ (q0 U).hom) = B.ι ≫ T.hom
      rw [← Category.assoc, hr]
      have hB : (coprod.inr : U.toScheme ⟶ (q0 U).left) ≫ (q0 U).hom = U.ι :=
        coprod.inr_desc (𝟙 S) U.ι
      simpa only [fB, Category.assoc, hB, b] using IsOpenImmersion.lift_fac U.ι (B.ι ≫ T.hom) _
  · intro x
    change label (U := U) (e x) = χ x
    cases hx : χ x
    · let y : A.toScheme := ⟨x, hx⟩
      have he : e x = fA y :=
        congrArg (fun k : A.toScheme ⟶ (q0 U).left => k y) hl
      rw [he]
      simpa only [fA, Scheme.Hom.comp_apply] using
        qb (U := U) (T.hom (A.ι y))
    · let y : B.toScheme := ⟨x, hx⟩
      have he : e x = fB y :=
        congrArg (fun k : B.toScheme ⟶ (q0 U).left => k y) hr
      rw [he]
      simpa only [fB, Scheme.Hom.comp_apply] using qf (U := U) (b y)

private theorem qc {A S Y T : Scheme.{u}} (j : A ⟶ Y) (π : Y ⟶ S)
    [IsOpenImmersion j] [Mono (j ≫ π)] (f g : T ⟶ Y)
    (hf : Set.range f ⊆ Set.range j) (hg : Set.range g ⊆ Set.range j)
    (h : f ≫ π = g ≫ π) : f = g := by
  let a := IsOpenImmersion.lift j f hf
  let b := IsOpenImmersion.lift j g hg
  have ha : a ≫ j = f := IsOpenImmersion.lift_fac j f hf
  have hb : b ≫ j = g := IsOpenImmersion.lift_fac j g hg
  have hab : a = b := by
    rw [← cancel_mono (j ≫ π), ← Category.assoc, ← Category.assoc, ha, hb, h]
  rw [← ha, ← hb, hab]

private theorem qe {S : Scheme.{u}} {U : S.Opens} {x : (q0 U).left}
    (h : label (U := U) x = false) : x ∈ Set.range (coprod.inl : S ⟶ (q0 U).left) := by
  obtain ⟨p | p, rfl⟩ := (coprodMk S U.toScheme).surjective x
  · exact ⟨p, (coprodMk_inl S U.toScheme p).symm⟩
  · simp [qf] at h

private theorem qd {S : Scheme.{u}} {U : S.Opens} {x : (q0 U).left}
    (h : label (U := U) x = true) : x ∈ Set.range (coprod.inr : U.toScheme ⟶ (q0 U).left) := by
  obtain ⟨p | p, rfl⟩ := (coprodMk S U.toScheme).surjective x
  · simp [qb] at h
  · exact ⟨p, (coprodMk_inr S U.toScheme p).symm⟩

private theorem qo {S : Scheme.{u}} {U : S.Opens} {T : Over S}
    (f g : T ⟶ q0 U) (h : ∀ x, label (U := U) (f.left x) = label (U := U) (g.left x)) :
    f = g := by
  apply Over.OverMorphism.ext
  let χ : T.left → Bool := fun x => label (U := U) (f.left x)
  have hχ : Continuous χ := qg.comp f.left.continuous
  have hbranch (b : Bool) (k : T ⟶ q0 U)
      (hk : ∀ x, label (U := U) (k.left x) = χ x)
      (x : (q3 χ hχ b).toScheme) :
      label (U := U) (((q3 χ hχ b).ι ≫ k.left) x) = b := by
    rw [Scheme.Hom.comp_apply, hk]
    exact x.property
  have hw (b : Bool) :
      ((q3 χ hχ b).ι ≫ f.left) ≫ (q0 U).hom =
        ((q3 χ hχ b).ι ≫ g.left) ≫ (q0 U).hom := by
    rw [Category.assoc, Category.assoc, f.w, g.w]
  apply (q9 χ hχ).hom_ext
  rintro ⟨⟨⟩⟩
  · let l : S ⟶ (q0 U).left := coprod.inl
    haveI : IsOpenImmersion l := by dsimp [l]; infer_instance
    haveI : Mono (l ≫ (q0 U).hom) := by
      change Mono ((coprod.inl : S ⟶ S ⨿ U.toScheme) ≫ coprod.desc (𝟙 S) U.ι)
      rw [coprod.inl_desc]
      infer_instance
    apply qc l (q0 U).hom
    · rintro _ ⟨x, rfl⟩
      exact qe (hbranch false f (fun _ => rfl) x)
    · rintro _ ⟨x, rfl⟩
      exact qe (hbranch false g (fun x => (h x).symm) x)
    · exact hw false
  · let r : U.toScheme ⟶ (q0 U).left := coprod.inr
    haveI : IsOpenImmersion r := by dsimp [r]; infer_instance
    haveI : Mono (r ≫ (q0 U).hom) := by
      change Mono ((coprod.inr : U.toScheme ⟶ S ⨿ U.toScheme) ≫ coprod.desc (𝟙 S) U.ι)
      rw [coprod.inr_desc]
      infer_instance
    apply qc r (q0 U).hom
    · rintro _ ⟨x, rfl⟩
      exact qd (hbranch true f (fun _ => rfl) x)
    · rintro _ ⟨x, rfl⟩
      exact qd (hbranch true g (fun x => (h x).symm) x)
    · exact hw true

open Opposite
open scoped MonObj

private def qu {S : Scheme.{u}} (U : S.Opens) (T : Over S) :
    AddSubgroup C(T.left, Bool) where
  carrier := { f | ∀ x, f x = true → T.hom x ∈ U }
  zero_mem' := by simp [Bool.zero_eq_false]
  add_mem' := by
    intro f g hf hg x hx
    by_contra hn
    have hfx : f x = false := by
      cases h : f x <;> simp_all
    have hgx : g x = false := by
      cases h : g x <;> simp_all
    simp [ContinuousMap.add_apply, Bool.add_eq_xor, hfx, hgx] at hx
  neg_mem' := by
    intro f hf x hx
    exact hf x (by simpa [Bool.neg_eq_id] using hx)

private def qi {S : Scheme.{u}} (U : S.Opens) : (Over S)ᵒᵖ ⥤ GrpCat where
  obj T := GrpCat.of (Multiplicative (qu U T.unop))
  map {T V} f := GrpCat.ofHom {
    toFun := fun g => Multiplicative.ofAdd
      ⟨g.toAdd.1.comp ⟨f.unop.left, f.unop.left.continuous⟩, fun x hx => by
        have hw := congrArg (fun k : V.unop.left ⟶ S => k x) f.unop.w
        rw [Scheme.Hom.comp_apply] at hw
        rw [← hw]
        exact g.toAdd.2 _ hx⟩
    map_one' := by rfl
    map_mul' := by intros; rfl }
  map_id := by intros; rfl
  map_comp := by intros; rfl

private def q8 {S : Scheme.{u}} (U : S.Opens) :
    (qi U ⋙ forget _).RepresentableBy (q0 U) where
  homEquiv {T} := Equiv.ofBijective (fun f => Multiplicative.ofAdd
    ⟨⟨fun x => label (U := U) (f.left x), qg.comp f.left.continuous⟩,
      fun x hx => by
        have hw := congrArg (fun k : T.left ⟶ S => k x) f.w
        rw [Scheme.Hom.comp_apply] at hw
        rw [← hw]
        exact qp hx⟩) (by
    constructor
    · intro f g h
      apply qo
      intro x
      exact congrArg (fun p : Multiplicative (qu U T) => p.toAdd.1 x) h
    · intro p
      let l := qv (U := U) T p.toAdd.1 p.toAdd.1.continuous p.toAdd.2
      refine ⟨l.1, ?_⟩
      change Multiplicative.ofAdd _ = Multiplicative.ofAdd p.toAdd
      congr 1
      apply Subtype.ext
      ext x
      exact l.2 x)
  homEquiv_comp := by intros; rfl

private abbrev q7 {S : Scheme.{u}} (U : S.Opens) : Grp (Over S) :=
  { X := q0 U, grp := GrpObj.ofRepresentableBy _ (qi U) (q8 U) }

private abbrev qm {S : Scheme.{u}} (U : S.Opens) : 𝟙_ (Over S) ⟶ q0 U :=
  @MonObj.one (Over S) _ _ (q0 U) (q7 U).grp.toMonObj

private abbrev qq {S : Scheme.{u}} (U : S.Opens) : q0 U ⊗ q0 U ⟶ q0 U :=
  @MonObj.mul (Over S) _ _ (q0 U) (q7 U).grp.toMonObj

private theorem qs {S : Scheme.{u}} (U : S.Opens) (x : (𝟙_ (Over S)).left) :
    label (U := U) ((qm U).left x) = false := by
  let α := q8 U
  change ((α.homEquiv (α.homEquiv.symm 1)).toAdd.1 x : Bool) = false
  rw [Equiv.apply_symm_apply]
  rfl

private theorem qt {S : Scheme.{u}} (U : S.Opens)
    (x : (q0 U ⊗ q0 U).left) :
    label (U := U) ((qq U).left x) =
      label (U := U) ((CartesianMonoidalCategory.fst (q0 U) (q0 U)).left x) +
      label (U := U) ((CartesianMonoidalCategory.snd (q0 U) (q0 U)).left x) := by
  let α := q8 U
  change ((α.homEquiv (α.homEquiv.symm _)).toAdd.1 x : Bool) = _
  rw [Equiv.apply_symm_apply]
  rfl

private def q2 {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) :
    q0 U ⟶ q0 V :=
  Over.homMk (coprod.map (𝟙 S) (S.homOfLE h)) (by
    apply coprod.hom_ext <;> simp [q0])

private theorem ql {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) (p : S) :
    (q2 h).left ((coprod.inl : S ⟶ (q0 U).left) p) =
      (coprod.inl : S ⟶ (q0 V).left) p := by
  change ((coprod.inl : S ⟶ (q0 U).left) ≫ coprod.map (𝟙 S) (S.homOfLE h)) p = _
  rw [coprod.inl_map, Category.id_comp]

private theorem qk {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) (p : U.toScheme) :
    (q2 h).left ((coprod.inr : U.toScheme ⟶ (q0 U).left) p) =
      (coprod.inr : V.toScheme ⟶ (q0 V).left) (S.homOfLE h p) := by
  change ((coprod.inr : U.toScheme ⟶ (q0 U).left) ≫ coprod.map (𝟙 S) (S.homOfLE h)) p = _
  rw [coprod.inr_map, Scheme.Hom.comp_apply]

private theorem q5 {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) (x : (q0 U).left) :
    label (U := V) ((q2 h).left x) = label (U := U) x := by
  obtain ⟨p | p, rfl⟩ := (coprodMk S U.toScheme).surjective x
  · rw [coprodMk_inl, ql, qb, qb]
  · rw [coprodMk_inr, qk, qf, qf]

private def qr {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) :
    q7 U ⟶ q7 V :=
  Grp.homMk'' (q2 h)
    (by
      apply qo
      intro x
      change label (U := V) ((q2 h).left ((qm U).left x)) =
        label (U := V) ((qm V).left x)
      rw [q5, qs, qs])
    (by
      apply qo
      intro x
      let k := (q2 h ⊗ₘ q2 h).left
      change label (U := V) ((q2 h).left ((qq U).left x)) =
        label (U := V) ((qq V).left (k x))
      rw [q5, qt, qt]
      rw [Over.fst_left, Over.snd_left, Over.fst_left, Over.snd_left]
      change _ + _ = label (U := V) ((k ≫ pullback.fst (q0 V).hom (q0 V).hom) x) +
        label (U := V) ((k ≫ pullback.snd (q0 V).hom (q0 V).hom) x)
      have hf : k ≫ pullback.fst (q0 V).hom (q0 V).hom =
          pullback.fst (q0 U).hom (q0 U).hom ≫ (q2 h).left :=
        Over.tensorHom_left_fst (q0 V).hom (q0 V).hom (q2 h) (q2 h)
      have hs : k ≫ pullback.snd (q0 V).hom (q0 V).hom =
          pullback.snd (q0 U).hom (q0 U).hom ≫ (q2 h).left :=
        Over.tensorHom_left_snd (q0 V).hom (q0 V).hom (q2 h) (q2 h)
      rw [hf, hs]
      simp only [Scheme.Hom.comp_apply, q5])

private abbrev R := MvPolynomial ℕ (ULift.{u} ℚ)
private abbrev base := Spec (CommRingCat.of R)

private def q6 (a : ℕ → ULift ℚ) : PrimeSpectrum R :=
  PrimeSpectrum.comap (MvPolynomial.eval a) ⟨⊥, Ideal.isPrime_bot⟩

private def qa : PrimeSpectrum R := q6 0

private theorem qj : qa.asIdeal.IsMaximal := by
  change (Ideal.comap (MvPolynomial.eval (0 : ℕ → ULift ℚ)) (⊥ : Ideal (ULift ℚ))).IsMaximal
  apply Ideal.comap_isMaximal_of_surjective
  intro x
  exact ⟨MvPolynomial.C x, MvPolynomial.eval_C _⟩

private def q1 : base.Opens :=
  ⟨({qa} : Set (PrimeSpectrum R))ᶜ,
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal qa).mpr qj).isOpen_compl⟩

private theorem q4 (a : ℕ → ULift ℚ) (n : ℕ) :
    MvPolynomial.X n ∈ (q6 a).asIdeal ↔ a n = 0 := by
  change MvPolynomial.eval a (MvPolynomial.X n) ∈ (⊥ : Ideal (ULift ℚ)) ↔ a n = 0
  simp

private theorem qn (p : PrimeSpectrum R)
    (h : ∀ n : ℕ, MvPolynomial.X n ∈ p.asIdeal) : qa.asIdeal ≤ p.asIdeal := by
  let q := Ideal.Quotient.mk p.asIdeal
  have he : q = (q.comp MvPolynomial.C).comp (MvPolynomial.eval 0) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [RingHom.comp_apply]
    · intro n
      simp [RingHom.comp_apply, q, Ideal.Quotient.eq_zero_iff_mem, h n]
  intro x hx
  have hx' : MvPolynomial.eval (0 : ℕ → ULift ℚ) x = 0 := hx
  have he' := DFunLike.congr_fun he x
  rw [RingHom.comp_apply, hx', map_zero] at he'
  exact Ideal.Quotient.eq_zero_iff_mem.mp he'

private theorem qh : ¬ IsCompact (q1 : Set base) := by
  intro hc
  change IsCompact (({qa} : Set (PrimeSpectrum R))ᶜ) at hc
  let V (i : ℕ) := (PrimeSpectrum.basicOpen (MvPolynomial.X i : R) : Set (PrimeSpectrum R))
  have hcover : ({qa} : Set (PrimeSpectrum R))ᶜ ⊆ ⋃ i, V i := by
    intro p hp
    by_contra hm
    have hvars : ∀ n : ℕ, MvPolynomial.X n ∈ p.asIdeal := fun n => by
      by_contra hx
      exact hm (Set.mem_iUnion.mpr ⟨n, hx⟩)
    have hpe : qa.asIdeal = p.asIdeal :=
      qj.eq_of_le p.isPrime.ne_top (qn p hvars)
    apply hp
    exact PrimeSpectrum.ext hpe.symm
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover V (fun i => (PrimeSpectrum.basicOpen _).isOpen) hcover
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  let a (i : ℕ) : ULift ℚ := if i = n then 1 else 0
  have hpn : q6 a ≠ qa := by
    intro hp
    have hm : MvPolynomial.X n ∈ qa.asIdeal :=
      (q4 0 n).mpr rfl
    rw [← hp, q4] at hm
    simp [a] at hm
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs (show q6 a ∈ {qa}ᶜ from hpn))
  obtain ⟨hjs, hjV⟩ := Set.mem_iUnion.mp hj
  have hjn : j ≠ n := fun h => hn (h ▸ hjs)
  exact hjV ((q4 a j).mpr (if_neg hjn))

private theorem groupCounterexample :
    ∃ (S : Scheme.{u}) (G H : Grp (Over S)) (g : G.X.left) (i : H ⟶ G),
      IsFinite G.X.hom ∧
        IsOpenImmersion i.hom.hom.left ∧
        Set.range i.hom.hom.left = ({g} : Set G.X.left)ᶜ ∧
        ¬ IsAffineHom H.X.hom := by
  let top : (base.{u}).Opens := ⊤
  let g : (q0 top).left := (coprod.inr : top.toScheme ⟶ (q0 top).left) ⟨qa.{u}, trivial⟩
  refine ⟨base.{u}, q7 top, q7 q1.{u}, g, qr le_top, ?_, ?_, ?_, ?_⟩
  · change IsFinite (coprod.desc (𝟙 base.{u}) top.ι)
    have : IsIso top.ι := (show IsIso (base.{u}).topIso.hom by infer_instance)
    infer_instance
  · change IsOpenImmersion (coprod.map (𝟙 base.{u}) ((base.{u}).homOfLE (show q1.{u} ≤ top from le_top)))
    exact IsZariskiLocalAtTarget.coprodMap (P := @IsOpenImmersion) _ _ (by infer_instance)
      (by infer_instance)
  · change Set.range (q2 (show q1.{u} ≤ top from le_top)).left = {g}ᶜ
    ext x
    obtain ⟨p | p, rfl⟩ := (coprodMk base.{u} top.toScheme).surjective x
    · rw [coprodMk_inl]
      constructor
      · intro _ hEq
        exact inl_ne_inr _ _ _ _ hEq
      · intro _
        exact ⟨(coprod.inl : base.{u} ⟶ (q0 q1.{u}).left) p, ql _ _⟩
    · rw [coprodMk_inr]
      have hr (u : (q1.{u}).toScheme) :
          (q2 (show q1.{u} ≤ top from le_top)).left
              ((coprod.inr : (q1.{u}).toScheme ⟶ (q0 q1.{u}).left) u) =
            (coprod.inr : top.toScheme ⟶ (q0 top).left) ⟨u.1, trivial⟩ := by
        rw [qk]
        congr 1
        apply Subtype.ext
        exact Scheme.homOfLE_apply _ _
      constructor
      · rintro ⟨y, hy⟩
        have hlabel := q5 (show q1.{u} ≤ top from le_top) y
        rw [hy, qf] at hlabel
        obtain ⟨z | z, rfl⟩ := (coprodMk base.{u} (q1.{u}).toScheme).surjective y
        · simp [qb] at hlabel
        · rw [coprodMk_inr, hr] at hy
          have he := ((coprod.inr : top.toScheme ⟶ (q0 top).left).isOpenEmbedding).injective hy
          have hneq : p.1 ≠ qa.{u} := by
            rw [← he]
            exact z.2
          intro he'
          apply hneq
          exact congrArg Subtype.val
            (((coprod.inr : top.toScheme ⟶ (q0 top).left).isOpenEmbedding).injective he')
      · intro hp
        have hneq : p.1 ≠ qa.{u} := fun h => hp (congrArg (coprod.inr : top.toScheme ⟶ _) (Subtype.ext h))
        exact ⟨(coprod.inr : (q1.{u}).toScheme ⟶ (q0 q1.{u}).left) ⟨p.1, hneq⟩, hr _⟩
  · change ¬ IsAffineHom (coprod.desc (𝟙 base.{u}) (q1.{u}).ι)
    intro hf
    haveI := hf
    have : IsAffine (base.{u} ⨿ (q1.{u}).toScheme) :=
      isAffine_of_isAffineHom (coprod.desc (𝟙 base.{u}) (q1.{u}).ι)
    have hcl : IsClosed (Set.range (coprod.inr : (q1.{u}).toScheme ⟶ base.{u} ⨿ (q1.{u}).toScheme)) := by
      rw [← (isCompl_range_inl_inr base.{u} (q1.{u}).toScheme).compl_eq]
      exact (IsOpenImmersion.isOpen_range (coprod.inl : base.{u} ⟶ base.{u} ⨿ (q1.{u}).toScheme)).isClosed_compl
    have hc := hcl.isCompact.image (coprod.desc (𝟙 base.{u}) (q1.{u}).ι).continuous
    rw [← Set.range_comp] at hc
    have hc' : IsCompact (Set.range ((coprod.inr : (q1.{u}).toScheme ⟶
        base.{u} ⨿ (q1.{u}).toScheme) ≫ coprod.desc (𝟙 base.{u}) (q1.{u}).ι)) := hc
    rw [coprod.inr_desc, Scheme.Opens.range_ι] at hc'
    exact qh hc'

end
end OMA.P_mo_142920

theorem OMA.solution : type_of% @OMA.S_mo_142920.main := by
  exact OMA.P_mo_142920.groupCounterexample
