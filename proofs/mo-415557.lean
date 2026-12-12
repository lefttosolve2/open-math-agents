import OMAStatements.S_mo_415557
open CategoryTheory
open scoped Classical

universe u v w v' w'

namespace OMA.Mo415557

private def Gaunt (C : Type v) [Category.{w} C] : Prop :=
  ∀ {X Y : C} (e : X ≅ Y), ∃ h : X = Y, e.hom = eqToHom h

private lemma q0 {C : Type v} {D : Type v'} [Category.{w} C]
    [Category.{w'} D] (F : C ⥤ D) [F.Faithful] (hinj : Function.Injective F.obj)
    (hD : Gaunt D) : Gaunt C := by
  intro X Y e
  obtain ⟨h, he⟩ := hD (F.mapIso e)
  have hXY := hinj h
  subst Y
  exact ⟨rfl, F.map_injective (by simpa using he)⟩

private lemma q1 {C : Type v} {D : Type v'} [Category.{w} C]
    [Category.{w'} D] (hD : Gaunt D) {F G : C ⥤ D} (e : F ≅ G) : F = G := by
  choose hobj hmap using fun X => hD (e.app X)
  exact Functor.ext_of_iso e hobj hmap

private structure q3 {C : Type v} [Category.{w} C] {X : C} (p : X ⟶ X) where
  obj : C
  inclusion : obj ⟶ X
  projection : X ⟶ obj
  retract : inclusion ≫ projection = 𝟙 obj
  factor : projection ≫ inclusion = p

private noncomputable def q2 {C : Type v} [Category.{w} C]
    [IsIdempotentComplete C] {X : C} {p : X ⟶ X} (hp : p ≫ p = p) : q3 p :=
  (show Nonempty (q3 p) from by
    obtain ⟨Y, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X p hp
    exact ⟨⟨Y, i, e, hi, he⟩⟩).some

private def q3.map {C : Type v} {D : Type v'} [Category.{w} C] [Category.{w'} D]
    {X : C} {p : X ⟶ X} (s : q3 p) (F : C ⥤ D) : q3 (F.map p) where
  obj := F.obj s.obj
  inclusion := F.map s.inclusion
  projection := F.map s.projection
  retract := by rw [← F.map_comp, s.retract, F.map_id]
  factor := by rw [← F.map_comp, s.factor]

private lemma q4 {D : Type v} [Category.{w} D] (hD : Gaunt D)
    {X : D} {p : X ⟶ X} (s t : q3 p) : s = t := by
  have fixedP (a : q3 p) : p ≫ a.projection = a.projection := by
    calc
      p ≫ a.projection = (a.projection ≫ a.inclusion) ≫ a.projection :=
        congrArg (· ≫ a.projection) a.factor.symm
      _ = a.projection := by rw [Category.assoc, a.retract, Category.comp_id]
  let e : s.obj ≅ t.obj :=
    ⟨s.inclusion ≫ t.projection, t.inclusion ≫ s.projection,
      by simp [Category.assoc, ← Category.assoc t.projection, t.factor, fixedP, s.retract],
      by simp [Category.assoc, ← Category.assoc s.projection, s.factor, fixedP, t.retract]⟩
  obtain ⟨h, he⟩ := hD e
  rcases s with ⟨S, i, r, hir, hri⟩
  rcases t with ⟨T, j, q, hjq, hqj⟩
  change S = T at h
  subst T
  change i ≫ q = 𝟙 S at he
  have hij : i = j := by
    calc
      i = i ≫ p := by rw [← hri, ← Category.assoc, hir, Category.id_comp]
      _ = (i ≫ q) ≫ j := by rw [Category.assoc, hqj]
      _ = j := by rw [he, Category.id_comp]
  have hrq : r = q := by
    calc
      r = r ≫ (i ≫ q) := by rw [he, Category.comp_id]
      _ = p ≫ q := by rw [← Category.assoc, hri]
      _ = q := by rw [← hqj, Category.assoc, hjq, Category.comp_id]
  cases hij
  cases hrq
  rfl

private structure Edge (C : Type v) [Category.{w} C] where
  source : C
  target : C
  hom : source ⟶ target

private def edge {C : Type v} [Category.{w} C] {X Y : C} (f : X ⟶ Y) : Edge C :=
  ⟨X, Y, f⟩

private lemma q5 {C : Type v} [Category.{w} C] {X Y : C} :
    Function.Injective (edge (X := X) (Y := Y)) := by
  intro f g h
  injection h

private def Edge.map {C : Type v} {D : Type v'} [Category.{w} C] [Category.{w'} D]
    (F : C ⥤ D) (a : Edge C) : Edge D :=
  edge (F.map a.hom)

private lemma q6 {D : Type v} [Category.{w} D] (hD : Gaunt D)
    {X Y : D} {p : X ⟶ X} {q : Y ⟶ Y} (h : edge p = edge q)
    (s : q3 p) (t : q3 q) :
    edge s.inclusion = edge t.inclusion ∧ edge s.projection = edge t.projection := by
  have ho : X = Y := congrArg Edge.source h
  subst Y
  have hp := q5 h
  subst q
  cases q4 hD s t
  exact ⟨rfl, rfl⟩

private noncomputable def q7 {D : Type v} [Category.{w} D]
    (a b : Edge D) : Edge D :=
  if h : a.target = b.source then edge (a.hom ≫ eqToHom h ≫ b.hom) else a

private lemma q8 {D : Type v} [Category.{w} D] {X Y Z : D}
    (f : X ⟶ Y) (g : Y ⟶ Z) : q7 (edge f) (edge g) = edge (f ≫ g) := by
  unfold q7
  rw [dif_pos (show (edge f).target = (edge g).source from rfl)]
  change edge (f ≫ eqToHom (rfl : Y = Y) ≫ g) = _
  simp

private noncomputable def q9 {D : Type v} [Category.{w} D]
    [IsIdempotentComplete D] {X : D} (p : X ⟶ X) (fallback : Edge D) : Edge D × Edge D :=
  if hp : p ≫ p = p then
    let s := q2 hp
    (edge s.inclusion, edge s.projection)
  else (fallback, fallback)

private noncomputable def qa {D : Type v} [Category.{w} D] [IsIdempotentComplete D]
    (a : Edge D) : Edge D × Edge D :=
  if h : a.target = a.source then q9 (a.hom ≫ eqToHom h) a
  else (a, a)

private lemma qb {D : Type v} [Category.{w} D] [IsIdempotentComplete D]
    {X : D} {p : X ⟶ X} (hp : p ≫ p = p) :
    qa (edge p) =
      (edge (q2 hp).inclusion, edge (q2 hp).projection) := by
  unfold qa
  rw [dif_pos (show (edge p).target = (edge p).source from rfl)]
  change q9 (p ≫ eqToHom (rfl : X = X)) (edge p) = _
  rw [eqToHom_refl, Category.comp_id]
  exact dif_pos hp

section Generated

variable {C : Type v} {A : Type v'} [Category.{v} C] [Category.{w'} A]
variable [IsIdempotentComplete A] (η : C ⥤ A)

private inductive Generated : Edge A → Prop
  | image (a : Edge C) : Generated (a.map η)
  | source {a : Edge A} : Generated a → Generated (edge (𝟙 a.source))
  | target {a : Edge A} : Generated a → Generated (edge (𝟙 a.target))
  | comp {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} :
      Generated (edge f) → Generated (edge g) → Generated (edge (f ≫ g))
  | inclusion {X : A} {p : X ⟶ X} (hp : p ≫ p = p) :
      Generated (edge p) → Generated (edge (q2 hp).inclusion)
  | projection {X : A} {p : X ⟶ X} (hp : p ≫ p = p) :
      Generated (edge p) → Generated (edge (q2 hp).projection)

private inductive Code (C : Type v) [Category.{v} C] : Type v
  | image : Edge C → Code C
  | source : Code C → Code C
  | target : Code C → Code C
  | comp : Code C → Code C → Code C
  | inclusion : Code C → Code C
  | projection : Code C → Code C

private noncomputable def qc : Code C → Edge A
  | .image a => a.map η
  | .source t => edge (𝟙 (qc t).source)
  | .target t => edge (𝟙 (qc t).target)
  | .comp t s => q7 (qc t) (qc s)
  | .inclusion t => (qa (qc t)).1
  | .projection t => (qa (qc t)).2

private lemma qd {a : Edge A} (ha : Generated η a) :
    ∃ t, qc η t = a := by
  induction ha with
  | image a => exact ⟨.image a, rfl⟩
  | source _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.source t, by
      rw [qc]
      exact congrArg (fun a => edge (𝟙 a.source)) ht⟩
  | target _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.target t, by
      rw [qc]
      exact congrArg (fun a => edge (𝟙 a.target)) ht⟩
  | comp _ _ ihf ihg =>
    obtain ⟨t, ht⟩ := ihf
    obtain ⟨s, hs⟩ := ihg
    exact ⟨.comp t s, by simp only [qc, ht, hs, q8]⟩
  | inclusion hp _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.inclusion t, by simp only [qc, ht, qb hp]⟩
  | projection hp _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.projection t, by simp only [qc, ht, qb hp]⟩

private def qe := {X : A // Generated η (edge (𝟙 X))}

private instance : Category.{w'} (qe η) where
  Hom X Y := {f : X.val ⟶ Y.val // Generated η (edge f)}
  id X := ⟨𝟙 X.val, X.property⟩
  comp f g := ⟨f.val ≫ g.val, .comp f.property g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

private def inclusion : qe η ⥤ A where
  obj X := X.val
  map f := f.val

private instance : (inclusion η).Faithful where
  map_injective h := Subtype.val_injective h

private def image : C ⥤ qe η where
  obj X := ⟨η.obj X, by simpa [Edge.map, edge] using (Generated.image (η := η) (edge (𝟙 X)))⟩
  map f := ⟨η.map f, .image (edge f)⟩
  map_id X := Subtype.ext (η.map_id X)
  map_comp f g := Subtype.ext (η.map_comp f g)

private instance : Small.{v} (qe η) :=
  small_of_injective_of_exists (qc η)
    (g := fun X : qe η => edge (𝟙 X.val))
    (fun _X _Y h => Subtype.ext (congrArg Edge.source h))
    (fun X => qd η X.property)

private instance locallySmallGenerated : LocallySmall.{v} (qe η) where
  hom_small _X _Y :=
    small_of_injective_of_exists (qc η) (g := fun f : _X ⟶ _Y => edge f.val)
      (fun _f _g h => Subtype.ext (q5 h)) (fun f => qd η f.property)

private noncomputable def qf {X : qe η} {p : X ⟶ X}
    (hp : p.val ≫ p.val = p.val) : q3 p :=
  let s := q2 hp
  have hi : Generated η (edge s.inclusion) := .inclusion hp p.property
  have he : Generated η (edge s.projection) := .projection hp p.property
  ⟨⟨s.obj, hi.source⟩, ⟨s.inclusion, hi⟩, ⟨s.projection, he⟩,
    Subtype.ext s.retract, Subtype.ext s.factor⟩

private instance : IsIdempotentComplete (qe η) where
  idempotents_split _X _p hp :=
    let s := qf η (congrArg Subtype.val hp)
    ⟨s.obj, s.inclusion, s.projection, s.retract, s.factor⟩

private def qg {a : Edge A} (ha : Generated η a) : Edge (qe η) :=
  edge (X := ⟨a.source, ha.source⟩) (Y := ⟨a.target, ha.target⟩) ⟨a.hom, ha⟩

variable {D : Type v} [Category.{v} D]

private def qh (F : qe η ⥤ D) {a : Edge A} (ha : Generated η a) :
    Edge D :=
  (qg η ha).map F

private lemma qi (F : qe η ⥤ D) {a : Edge A}
    (ha : Generated η a) :
    qh η F ha.source = edge (𝟙 (qh η F ha).source) := by
  change edge (F.map (𝟙 _)) = _
  rw [F.map_id]
  rfl

private lemma qj (F : qe η ⥤ D) {a : Edge A}
    (ha : Generated η a) :
    qh η F ha.target = edge (𝟙 (qh η F ha).target) := by
  change edge (F.map (𝟙 _)) = _
  rw [F.map_id]
  rfl

private lemma qk (F : qe η ⥤ D) {X Y Z : A}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Generated η (edge f)) (hg : Generated η (edge g)) :
    qh η F (hf.comp hg) =
      q7 (qh η F hf) (qh η F hg) := by
  let X' : qe η := ⟨X, hf.source⟩
  let Y' : qe η := ⟨Y, hf.target⟩
  let Z' : qe η := ⟨Z, hg.target⟩
  let f' : X' ⟶ Y' := ⟨f, hf⟩
  let g' : Y' ⟶ Z' := ⟨g, hg⟩
  change edge (F.map (f' ≫ g')) = _
  rw [F.map_comp]
  exact (q8 _ _).symm

private lemma ql {X Y X' Y' : D} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : edge f = edge g) : HEq f g := by
  have hx : X = X' := congrArg Edge.source h
  have hy : Y = Y' := congrArg Edge.target h
  subst X' Y'
  exact heq_of_eq (q5 h)

private lemma qm (hD : Gaunt D) {F G : qe η ⥤ D}
    (h : image η ⋙ F = image η ⋙ G) {a : Edge A} (ha : Generated η a) :
    qh η F ha = qh η G ha := by
  induction ha with
  | image a =>
    change a.map (image η ⋙ F) = a.map (image η ⋙ G)
    rw [h]
  | source ha ih =>
    rw [qi, qi]
    exact congrArg (fun a => edge (𝟙 a.source)) ih
  | target ha ih =>
    rw [qj, qj]
    exact congrArg (fun a => edge (𝟙 a.target)) ih
  | comp hf hg ihf ihg =>
    rw [qk η F hf hg, qk η G hf hg, ihf, ihg]
  | inclusion hp ha ih =>
    exact (q6 hD ih
      ((qf η hp).map F) ((qf η hp).map G)).1
  | projection hp ha ih =>
    exact (q6 hD ih
      ((qf η hp).map F) ((qf η hp).map G)).2

private lemma qn (hD : Gaunt D) :
    Function.Injective (fun F : qe η ⥤ D => image η ⋙ F) := by
  intro F G h
  apply Functor.hext
  · intro X
    exact congrArg Edge.source (qm η hD h X.property)
  · intro X Y f
    exact ql (qm η hD h f.property)

end Generated

section Product

variable {I : Type v} (D : I → Type v') [∀ i, Category.{w'} (D i)]

private lemma qo (hD : ∀ i, Gaunt (D i)) : Gaunt ((i : I) → D i) := by
  intro X Y e
  have ho : X = Y := funext fun i => (hD i ((Pi.eval D i).mapIso e)).choose
  subst Y
  refine ⟨rfl, funext fun i => ?_⟩
  exact (hD i ((Pi.eval D i).mapIso e)).choose_spec

private lemma qp (hD : ∀ i, IsIdempotentComplete (D i)) :
    IsIdempotentComplete ((i : I) → D i) := by
  refine ⟨fun X p hp => ?_⟩
  let s (i : I) : q3 (p i) :=
    letI := hD i
    q2 (congrFun hp i)
  exact ⟨fun i => (s i).obj, fun i => (s i).inclusion, fun i => (s i).projection,
    funext fun i => (s i).retract, funext fun i => (s i).factor⟩

end Product

private def Local : ObjectProperty Cat.{u, u} :=
  fun D => Gaunt D ∧ IsIdempotentComplete D

private structure Test (C : Cat.{u, u}) where
  target : Cat.{u, u}
  isLocal : Local target
  functor : C ⥤ target

private abbrev qq (C : Cat.{u, u}) := (t : Test C) → t.target

private instance testProductComplete (C : Cat.{u, u}) : IsIdempotentComplete (qq C) :=
  qp (fun t : Test C => t.target) (fun t => t.isLocal.2)

private def qr (C : Cat.{u, u}) : C ⥤ qq C :=
  Functor.pi' fun t => t.functor

private abbrev qs (C : Cat.{u, u}) := qe (qr C)

private lemma qt (C : Cat.{u, u}) : Gaunt (qs C) :=
  q0 (inclusion (qr C)) Subtype.val_injective
    (qo (fun t : Test C => t.target) (fun t => t.isLocal.1))

private instance smallClosureHoms (C : Cat.{u, u}) : Small.{u} (ShrinkHoms (qs C)) :=
  inferInstanceAs (Small.{u} (qs C))

private abbrev qu (C : Cat.{u, u}) := Shrink.{u} (ShrinkHoms (qs C))

private noncomputable def qv (C : Cat.{u, u}) : qs C ≌ qu C :=
  (ShrinkHoms.equivalence.{u} (qs C)).trans (Shrink.equivalence.{u} _)

private lemma qw (C : Cat.{u, u}) : Local (Cat.of (qu C)) :=
  ⟨q0 (qv C).inverse (equivShrink _).symm.injective (qt C),
    Idempotents.Equivalence.isIdempotentComplete (qv C) inferInstance⟩

private noncomputable def qx (C : Cat.{u, u}) : C ⥤ qu C :=
  image (qr C) ⋙ (qv C).functor

private lemma qy (C D : Cat.{u, u}) (hD : Local D) :
    Function.Bijective (fun F : qu C ⥤ D => qx C ⋙ F) := by
  let E := qv C
  have he : E.functor ⋙ E.inverse = 𝟭 (qs C) :=
    q1 (qt C) E.unitIso.symm
  have ei : E.inverse ⋙ E.functor = 𝟭 (qu C) :=
    q1 (qw C).1 E.counitIso
  constructor
  · intro F G h
    have h' : E.functor ⋙ F = E.functor ⋙ G :=
      qn (qr C) hD.1 h
    calc
      F = (E.inverse ⋙ E.functor) ⋙ F := by rw [ei, Functor.id_comp]
      _ = (E.inverse ⋙ E.functor) ⋙ G := congrArg (E.inverse ⋙ ·) h'
      _ = G := by rw [ei, Functor.id_comp]
  · intro F
    let proj := inclusion (qr C) ⋙ Pi.eval (fun t : Test C => t.target) ⟨D, hD, F⟩
    refine ⟨E.inverse ⋙ proj, ?_⟩
    change (image (qr C) ⋙ (E.functor ⋙ E.inverse)) ⋙ proj = F
    rw [he, Functor.comp_id]
    rfl

private noncomputable def qz (C : Cat.{u, u}) : Local.FullSubcategory :=
  ⟨Cat.of (qu C), qw C⟩

private noncomputable def qA (C : Cat.{u, u}) (D : Local.FullSubcategory) :
    (qz C ⟶ D) ≃ (C ⟶ Local.ι.obj D) :=
  Equiv.ofBijective (fun (F : qz C ⟶ D) =>
    (qx C).toCatHom ≫ Local.ι.map F) (by
    constructor
    · intro F G h
      apply ObjectProperty.hom_ext
      apply Cat.ext
      exact (qy C D.obj D.property).1
        (congrArg Cat.Hom.toFunctor h)
    · intro F
      have hsurj : Function.Surjective (fun G : qu C ⥤ D.obj =>
          qx C ⋙ G) := (qy C D.obj D.property).2
      obtain ⟨G, hG⟩ := hsurj (Cat.Hom.toFunctor F)
      exact ⟨ObjectProperty.homMk G.toCatHom, Cat.ext hG⟩)

private lemma qB (C : Cat.{u, u}) (D D' : Local.FullSubcategory)
    (g : D ⟶ D') (f : qz C ⟶ D) :
    qA C D' (f ≫ g) = qA C D f ≫ Local.ι.map g := by
  let η : C ⟶ Local.ι.obj (qz C) := (qx C).toCatHom
  change η ≫ Local.ι.map (f ≫ g) = (η ≫ Local.ι.map f) ≫ Local.ι.map g
  rw [Functor.map_comp, Category.assoc]

private noncomputable def qC : Cat.{u, u} ⥤ Local.FullSubcategory :=
  Adjunction.leftAdjointOfEquiv qA qB

private noncomputable def qD : qC.{u} ⊣ Local.ι :=
  Adjunction.adjunctionOfEquivLeft qA qB

private lemma qE (C : Cat.{u, u}) :
    qD.unit.app C = (qx C).toCatHom := by
  change (qx C).toCatHom ≫ 𝟙 (Cat.of (qu C)) = _
  exact Category.comp_id _

open CategoryTheory.Idempotents

private abbrev qF := ULift.{u} (SingleObj (ULift.{u} Bool))

private instance exampleCategory : Category.{u} qF.{u} :=
  uliftCategory (SingleObj (ULift.{u} Bool))

private def star : qF.{u} := ⟨SingleObj.star _⟩

private lemma qG {X Y : qF.{u}} (h : X = Y) :
    eqToHom h = (1 : ULift.{u} Bool) := by
  subst Y
  rfl

private lemma qH (a : ULift.{u} Bool) : a * a = a := by
  obtain ⟨a⟩ := a
  cases a <;> rfl

private lemma qI : Gaunt (Karoubi qF.{u}) := by
  intro P Q e
  let f : ULift.{u} Bool := e.hom.f
  let g : ULift.{u} Bool := e.inv.f
  have hP := congrArg (fun f : P ⟶ P => f.f) e.hom_inv_id
  have hQ := congrArg (fun f : Q ⟶ Q => f.f) e.inv_hom_id
  change g * f = P.p at hP
  change f * g = Q.p at hQ
  have hpq : (P.p : ULift.{u} Bool) = Q.p := by
    rw [← hP, ← hQ, mul_comm]
  have hPQ : P = Q := by
    apply Karoubi.ext (Subsingleton.elim P.X Q.X)
    rw [qG]
    let p : ULift.{u} Bool := P.p
    let q : ULift.{u} Bool := Q.p
    change 1 * p = q * 1
    rw [one_mul, mul_one]
    exact hpq
  subst Q
  refine ⟨rfl, Karoubi.hom_ext _ _ ?_⟩
  let p : ULift.{u} Bool := P.p
  change f = p
  have hfixed := Karoubi.p_comp e.hom
  change f * p = f at hfixed
  calc
    f = f * p := hfixed.symm
    _ = f * (g * f) := congrArg (f * ·) hP.symm
    _ = g * (f * f) := mul_left_comm _ _ _
    _ = p := by rw [qH, hP]

private def qJ : star.{u} ⟶ star.{u} := (0 : ULift.{u} Bool)

private def qK : Karoubi qF.{u} :=
  ⟨star, qJ, qH _⟩

private def qL : q3 ((toKaroubi qF.{u}).map qJ) :=
  ⟨qK, qK.decompId_i, qK.decompId_p,
    qK.decompId.symm, qK.decomp_p.symm⟩

private lemma qM : qK.{u} ≠ (toKaroubi qF.{u}).obj star := by
  intro h
  have hf := congrArg (fun P : Karoubi qF.{u} => (P.p : ULift.{u} Bool).down) h
  exact Bool.false_ne_true hf

private abbrev qN : Cat.{u, u} := Cat.of qF.{u}

private lemma qO : ¬ Function.Surjective (qx qN.{u}).obj := by
  let K : Cat.{u, u} := Cat.of (Karoubi qF.{u})
  have hK : Local K := ⟨qI, inferInstanceAs (IsIdempotentComplete (Karoubi _))⟩
  let η : qF.{u} ⥤ qu qN.{u} := qx qN.{u}
  obtain ⟨F, hF⟩ := (qy qN.{u} K hK).2 (toKaroubi qF.{u})
  change η ⋙ F = toKaroubi qF.{u} at hF
  have hp₀ : qJ ≫ qJ = qJ := qH _
  have hp : η.map qJ ≫ η.map qJ = η.map qJ :=
    (η.map_comp qJ qJ).symm.trans (congrArg (fun f => η.map f) hp₀)
  let s := @q2 _ _ (qw qN.{u}).2 _ _ hp
  have hEdge : edge (F.map (η.map qJ)) = edge ((toKaroubi qF.{u}).map qJ) :=
    congrArg (fun G : qF.{u} ⥤ Karoubi qF.{u} => (edge qJ).map G) hF
  have hobj : F.obj s.obj = qK :=
    congrArg Edge.source (q6 hK.1 hEdge (s.map F) qL).1
  intro hsurj
  change Function.Surjective η.obj at hsurj
  obtain ⟨x, hx⟩ := hsurj s.obj
  have hx0 : x = star.{u} := Subsingleton.elim _ _
  refine qM (hobj.symm.trans ?_)
  exact (congrArg F.obj (hx.symm.trans (congrArg η.obj hx0))).trans (Functor.congr_obj hF star)

end OMA.Mo415557

theorem OMA.solution : type_of% @OMA.S_mo_415557.main := by
  open OMA.Mo415557 in
  refine ⟨Local, qC, qD, qN, ⟨star⟩, ?_⟩
  rw [qE]
  exact qO
