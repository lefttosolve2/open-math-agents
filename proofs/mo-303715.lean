import OMAStatements.S_mo_303715

/-
Crux: For every strict 2-category C, strict 2-monad T on C, and objects X, Y, Z,
for every f₁ f₂ : C.Hom1 X (T.obj Y) and g₁ g₂ : C.Hom1 Y (T.obj Z),
and for every a : C.Cell2 f₁ f₂ and b : C.Cell2 g₁ g₂,
  extend T (box (klHcomp T b a)) = horiz (extend T (box b)) (extend T (box a)).
Here box packages a 2-cell with its endpoints, horiz is packed horizontal
composition, and extend applies T and then left-whiskers by the target's μ.
-/

open OMA.S_mo_303715

namespace OMA
namespace Mo303715

private structure Box (C : Strict2Cat) (X Y : C.Obj) where
  src : C.Hom1 X Y
  dst : C.Hom1 X Y
  cell : C.Cell2 src dst

variable {C : Strict2Cat} {W X Y Z : C.Obj}

private def box {f g : C.Hom1 X Y} (a : C.Cell2 f g) : Box C X Y :=
  ⟨f, g, a⟩

private def ident (f : C.Hom1 X Y) : Box C X Y := box (C.id2 f)

private def horiz (b : Box C Y Z) (a : Box C X Y) : Box C X Z :=
  box (C.hcomp b.cell a.cell)

private def mapped (T : Strict2Monad C) (a : Box C X Y) : Box C (T.obj X) (T.obj Y) :=
  box (T.map2 a.cell)

private theorem box_cast {f f' g g' : C.Hom1 X Y} (hf : f = f') (hg : g = g')
    (a : C.Cell2 f g) : box (cast2 hf hg a) = box a := by
  cases hf
  cases hg
  rfl

private theorem box_eq_cell {f g : C.Hom1 X Y} {a b : C.Cell2 f g}
    (h : box a = box b) : a = b := by
  injection h

private theorem cast_of_box_eq {f f' g g' : C.Hom1 X Y} {a : C.Cell2 f g}
    {b : C.Cell2 f' g'} (h : box a = box b) (hf : f = f') (hg : g = g') :
    cast2 hf hg a = b :=
  box_eq_cell ((box_cast hf hg a).trans h)

private theorem horiz_assoc (c : Box C Y Z) (b : Box C X Y) (a : Box C W X) :
    horiz c (horiz b a) = horiz (horiz c b) a := by
  change box (C.hcomp c.cell (C.hcomp b.cell a.cell)) = _
  rw [C.hcomp_assoc, box_cast]
  rfl

private theorem horiz_id (g : C.Hom1 Y Z) (f : C.Hom1 X Y) :
    horiz (ident g) (ident f) = ident (C.comp1 g f) := by
  change box (C.hcomp (C.id2 g) (C.id2 f)) = _
  rw [C.hcomp_id2]
  rfl

private theorem horiz_id_left (a : Box C X Y) : horiz (ident (C.id1 Y)) a = a := by
  change box (C.hcomp (C.id2 (C.id1 Y)) a.cell) = _
  rw [C.hcomp_id1_left, box_cast]
  cases a
  rfl

private theorem horiz_id_right (a : Box C X Y) : horiz a (ident (C.id1 X)) = a := by
  change box (C.hcomp a.cell (C.id2 (C.id1 X))) = _
  rw [C.hcomp_id1_right, box_cast]
  cases a
  rfl

variable (T : Strict2Monad C)

private theorem mapped_id (f : C.Hom1 X Y) : mapped T (ident f) = ident (T.map1 f) := by
  change box (T.map2 (C.id2 f)) = _
  rw [T.map2_id]
  rfl

private theorem mapped_horiz (b : Box C Y Z) (a : Box C X Y) :
    mapped T (horiz b a) = horiz (mapped T b) (mapped T a) := by
  change box (T.map2 (C.hcomp b.cell a.cell)) = _
  rw [T.map2_hcomp, box_cast]
  rfl

private theorem eta_natural (a : Box C X Y) :
    horiz (mapped T a) (ident (T.eta X)) = horiz (ident (T.eta Y)) a := by
  change box (C.hcomp (T.map2 a.cell) (C.id2 (T.eta X))) = _
  rw [T.eta_nat2, box_cast]
  rfl

private theorem mu_natural (a : Box C X Y) :
    horiz (mapped T a) (ident (T.mu X)) = horiz (ident (T.mu Y)) (mapped T (mapped T a)) := by
  change box (C.hcomp (T.map2 a.cell) (C.id2 (T.mu X))) = _
  rw [T.mu_nat2, box_cast]
  rfl

private def extend (a : Box C X (T.obj Y)) : Box C (T.obj X) (T.obj Y) :=
  horiz (ident (T.mu Y)) (mapped T a)

private def restrict (a : Box C (T.obj X) (T.obj Y)) : Box C X (T.obj Y) :=
  horiz a (ident (T.eta X))

private def AlgebraCell (a : Box C (T.obj X) (T.obj Y)) : Prop :=
  horiz a (ident (T.mu X)) = horiz (ident (T.mu Y)) (mapped T a)

private theorem extend_alg (a : Box C X (T.obj Y)) : AlgebraCell T (extend T a) := by
  unfold AlgebraCell extend
  rw [← horiz_assoc, mu_natural]
  rw [mapped_horiz, mapped_id]
  simp only [horiz_assoc, horiz_id]
  rw [T.mu_assoc]

private theorem restrict_extend (a : Box C X (T.obj Y)) : restrict T (extend T a) = a := by
  unfold restrict extend
  rw [← horiz_assoc, eta_natural, horiz_assoc, horiz_id, T.mu_eta_left, horiz_id_left]

private theorem extend_restrict (a : Box C (T.obj X) (T.obj Y)) (h : AlgebraCell T a) :
    extend T (restrict T a) = a := by
  unfold extend restrict
  rw [mapped_horiz, mapped_id, horiz_assoc, ← h, ← horiz_assoc, horiz_id, T.mu_eta_right,
    horiz_id_right]

private theorem extend_injective {a b : Box C X (T.obj Y)} (h : extend T a = extend T b) :
    a = b :=
  (restrict_extend T a).symm.trans ((congrArg (restrict T) h).trans (restrict_extend T b))

private theorem extend_id (f : C.Hom1 X (T.obj Y)) :
    extend T (ident f) = ident (C.comp1 (T.mu Y) (T.map1 f)) := by
  rw [extend, mapped_id, horiz_id]

private def khoriz (b : Box C Y (T.obj Z)) (a : Box C X (T.obj Y)) : Box C X (T.obj Z) :=
  horiz (extend T b) a

private theorem box_klHcomp {f₁ f₂ : C.Hom1 X (T.obj Y)} {g₁ g₂ : C.Hom1 Y (T.obj Z)}
    (b : C.Cell2 g₁ g₂) (a : C.Cell2 f₁ f₂) :
    box (klHcomp T b a) = khoriz T (box b) (box a) :=
  horiz_assoc (ident (T.mu Z)) (mapped T (box b)) (box a)

private theorem extend_horiz (b : Box C Y (T.obj Z)) (a : Box C X (T.obj Y)) :
    extend T (khoriz T b a) = horiz (extend T b) (extend T a) := by
  change horiz (ident (T.mu Z)) (mapped T (horiz (extend T b) a)) = _
  rw [mapped_horiz, horiz_assoc]
  rw [← extend_alg T b, ← horiz_assoc]
  rfl

private theorem khoriz_assoc (c : Box C Y (T.obj Z)) (b : Box C X (T.obj Y))
    (a : Box C W (T.obj X)) :
    khoriz T (khoriz T c b) a = khoriz T c (khoriz T b a) := by
  change horiz (extend T (khoriz T c b)) a = horiz (extend T c) (horiz (extend T b) a)
  rw [extend_horiz, horiz_assoc]

-- Each use in the monad laws has matching endpoints. The fallback lets the
-- packed laws be stated without carrying proofs of composability.
private noncomputable def vert (b a : Box C X Y) : Box C X Y := by
  classical
  exact if h : a.dst = b.src then
    box (C.vcomp (cast2 h.symm rfl b.cell) a.cell)
  else
    ident a.src

private theorem vert_box {f g h : C.Hom1 X Y} (b : C.Cell2 g h) (a : C.Cell2 f g) :
    vert (box b) (box a) = box (C.vcomp b a) := by
  unfold vert
  rw [dif_pos (show (box a).dst = (box b).src from rfl)]
  rfl

private theorem extend_vert (b a : Box C X (T.obj Y)) (hab : a.dst = b.src) :
    extend T (vert b a) = vert (extend T b) (extend T a) := by
  rcases a with ⟨f, g, a⟩
  rcases b with ⟨g', h, b⟩
  change g = g' at hab
  subst g'
  change extend T (vert (box b) (box a)) = vert (extend T (box b)) (extend T (box a))
  rw [vert_box]
  change box (C.hcomp (C.id2 (T.mu Y)) (T.map2 (C.vcomp b a))) =
    vert (box (C.hcomp (C.id2 (T.mu Y)) (T.map2 b)))
      (box (C.hcomp (C.id2 (T.mu Y)) (T.map2 a)))
  rw [vert_box, T.map2_vcomp, C.interchange, C.vcomp_id_left]

private def Laws (horizontal : Box C X Y → Box C X Y → Box C X Y)
    (s u m : Box C X Y) : Prop :=
  vert m (horizontal u s) = s ∧
  vert m (horizontal s u) = s ∧
  vert m (horizontal m s) = vert m (horizontal s m)

private theorem packed_unit {s t u : C.Hom1 X Y} (m : C.Cell2 t s) (a : C.Cell2 u t)
    (h : u = s) :
    vert (box m) (box a) = box (C.id2 s) ↔ C.vcomp m a = cast2 h.symm rfl (C.id2 s) := by
  cases h
  rw [vert_box]
  exact ⟨box_eq_cell, congrArg box⟩

private theorem packed_assoc {s t u v : C.Hom1 X Y} (m : C.Cell2 t s) (a : C.Cell2 u t)
    (b : C.Cell2 v t) (h : v = u) :
    vert (box m) (box a) = vert (box m) (box b) ↔
      C.vcomp m a = C.vcomp m (cast2 h rfl b) := by
  cases h
  simp only [vert_box]
  exact ⟨box_eq_cell, congrArg box⟩

private theorem extend_laws_iff {A : C.Obj} {f : C.Hom1 A (T.obj A)}
    (u : C.Cell2 (T.eta A) f) (m : C.Cell2 (klComp1 T f f) f) :
    Laws (khoriz T) (ident f) (box u) (box m) ↔
      Laws horiz (extend T (ident f)) (extend T (box u)) (extend T (box m)) := by
  have hl : extend T (vert (box m) (khoriz T (box u) (ident f))) =
      vert (extend T (box m)) (horiz (extend T (box u)) (extend T (ident f))) := by
    rw [← extend_horiz, ← extend_vert T]
    exact congrArg Box.dst (box_klHcomp T u (C.id2 f)).symm
  have hr : extend T (vert (box m) (khoriz T (ident f) (box u))) =
      vert (extend T (box m)) (horiz (extend T (ident f)) (extend T (box u))) := by
    rw [← extend_horiz, ← extend_vert T]
    exact congrArg Box.dst (box_klHcomp T (C.id2 f) u).symm
  have h₁ : extend T (vert (box m) (khoriz T (box m) (ident f))) =
      vert (extend T (box m)) (horiz (extend T (box m)) (extend T (ident f))) := by
    rw [← extend_horiz, ← extend_vert T]
    exact congrArg Box.dst (box_klHcomp T m (C.id2 f)).symm
  have h₂ : extend T (vert (box m) (khoriz T (ident f) (box m))) =
      vert (extend T (box m)) (horiz (extend T (ident f)) (extend T (box m))) := by
    rw [← extend_horiz, ← extend_vert T]
    exact congrArg Box.dst (box_klHcomp T (C.id2 f) m).symm
  simp only [Laws, ← hl, ← hr, ← h₁, ← h₂]
  exact ⟨fun ⟨l, r, a⟩ => ⟨congrArg (extend T) l, congrArg (extend T) r, congrArg (extend T) a⟩,
    fun ⟨l, r, a⟩ => ⟨extend_injective T l, extend_injective T r, extend_injective T a⟩⟩


private theorem kl_left {A : C.Obj} (f : C.Hom1 A (T.obj A)) :
    klComp1 T (T.eta A) f = f := by
  rw [klComp1, C.comp1_assoc, T.mu_eta_right, C.comp1_id_left]

private theorem kl_right {A : C.Obj} (f : C.Hom1 A (T.obj A)) :
    klComp1 T f (T.eta A) = f := by
  rw [klComp1, T.eta_nat1, C.comp1_assoc, T.mu_eta_left, C.comp1_id_left]

private theorem kl_assoc {A : C.Obj} (f : C.Hom1 A (T.obj A)) :
    klComp1 T f (klComp1 T f f) = klComp1 T (klComp1 T f f) f := by
  have h := congrArg Box.src (khoriz_assoc T (ident f) (ident f) (ident f)).symm
  simpa only [khoriz, extend, horiz, ident, box, mapped, klComp1, C.comp1_assoc] using h

private theorem kleisli_laws {A : C.Obj} {f : C.Hom1 A (T.obj A)}
    (u : C.Cell2 (T.eta A) f) (m : C.Cell2 (klComp1 T f f) f) :
    Laws (khoriz T) (ident f) (box u) (box m) ↔
      (C.vcomp m (klHcomp T u (C.id2 f)) = cast2 (kl_left T f).symm rfl (C.id2 f)) ∧
      (C.vcomp m (klHcomp T (C.id2 f) u) = cast2 (kl_right T f).symm rfl (C.id2 f)) ∧
      (C.vcomp m (klHcomp T m (C.id2 f)) =
        C.vcomp m (cast2 (kl_assoc T f) rfl (klHcomp T (C.id2 f) m))) := by
  simp only [Laws, ident, ← box_klHcomp T,
    packed_unit m _ (kl_left T f), packed_unit m _ (kl_right T f),
    packed_assoc m _ _ (kl_assoc T f)]

private theorem ordinary_laws {A : C.Obj} {f : C.Hom1 A A}
    (u : C.Cell2 (C.id1 A) f) (m : C.Cell2 (C.comp1 f f) f) :
    Laws horiz (ident f) (box u) (box m) ↔
      (C.vcomp m (C.hcomp u (C.id2 f)) = cast2 (C.comp1_id_left f).symm rfl (C.id2 f)) ∧
      (C.vcomp m (C.hcomp (C.id2 f) u) = cast2 (C.comp1_id_right f).symm rfl (C.id2 f)) ∧
      (C.vcomp m (C.hcomp m (C.id2 f)) =
        C.vcomp m (cast2 (C.comp1_assoc f f f) rfl (C.hcomp (C.id2 f) m))) := by
  change (vert (box m) (box (C.hcomp u (C.id2 f))) = ident f ∧
    vert (box m) (box (C.hcomp (C.id2 f) u)) = ident f ∧
    vert (box m) (box (C.hcomp m (C.id2 f))) =
      vert (box m) (box (C.hcomp (C.id2 f) m))) ↔ _
  rw [ident, packed_unit _ _ (C.comp1_id_left f), packed_unit _ _ (C.comp1_id_right f),
    packed_assoc _ _ _ (C.comp1_assoc f f f)]

private def unpack (a : Box C X Y) {f g : C.Hom1 X Y} (hf : a.src = f) (hg : a.dst = g) :
    C.Cell2 f g :=
  cast2 hf hg a.cell

private theorem box_unpack (a : Box C X Y) {f g : C.Hom1 X Y}
    (hf : a.src = f) (hg : a.dst = g) : box (unpack a hf hg) = a := by
  rw [unpack, box_cast]
  cases a
  rfl

private theorem alg_ident {f : C.Hom1 (T.obj X) (T.obj Y)} :
    AlgebraCell T (ident f) ↔ C.comp1 f (T.mu X) = C.comp1 (T.mu Y) (T.map1 f) := by
  rw [AlgebraCell, mapped_id, horiz_id, horiz_id]
  exact ⟨congrArg Box.src, congrArg ident⟩

private theorem em_unit_alg {A : C.Obj} (n : EMFreeMonad T A) :
    AlgebraCell T (box n.monad.unit) := by
  have h := congrArg box n.unit_alg
  rw [box_cast] at h
  exact h

private theorem em_mult_alg {A : C.Obj} (n : EMFreeMonad T A) :
    AlgebraCell T (box n.monad.mult) := by
  have h := congrArg box n.mult_alg
  rw [box_cast] at h
  exact h

private def makeEM {A : C.Obj} (n : MonadIn C (T.obj A))
    (hs : AlgebraCell T (ident n.endo)) (hu : AlgebraCell T (box n.unit))
    (hm : AlgebraCell T (box n.mult)) : EMFreeMonad T A where
  monad := n
  endo_alg := (alg_ident T).mp hs
  unit_alg := by
    apply Eq.symm
    exact cast_of_box_eq (Eq.symm hu) _ _
  mult_alg := by
    apply Eq.symm
    exact cast_of_box_eq (Eq.symm hm) _ _


private theorem extend_comp1 (g : C.Hom1 Y (T.obj Z)) (f : C.Hom1 X (T.obj Y)) :
    C.comp1 (T.mu Z) (T.map1 (klComp1 T g f)) =
    C.comp1 (C.comp1 (T.mu Z) (T.map1 g)) (C.comp1 (T.mu Y) (T.map1 f)) :=
  congrArg Box.src ((congrArg (extend T) (box_klHcomp T (C.id2 g) (C.id2 f))).trans
    (extend_horiz T (ident g) (ident f)))

private theorem restrict_id (f : C.Hom1 (T.obj X) (T.obj Y)) :
    restrict T (ident f) = ident (C.comp1 f (T.eta X)) := by
  rw [restrict, horiz_id]

private theorem restrict_comp1 (g : C.Hom1 (T.obj Y) (T.obj Z))
    (f : C.Hom1 (T.obj X) (T.obj Y)) (h : AlgebraCell T (ident g)) :
    C.comp1 (C.comp1 g f) (T.eta X) =
      klComp1 T (C.comp1 g (T.eta Y)) (C.comp1 f (T.eta X)) := by
  have hg : C.comp1 (T.mu Z) (T.map1 (C.comp1 g (T.eta Y))) = g :=
    congrArg Box.src (extend_restrict T (ident g) h)
  rw [klComp1, C.comp1_assoc, hg, C.comp1_assoc]

private def forward {A : C.Obj} (m : KleisliMonad T A) : EMFreeMonad T A := by
  let f : C.Hom1 (T.obj A) (T.obj A) := C.comp1 (T.mu A) (T.map1 m.endo)
  let u : C.Cell2 (C.id1 (T.obj A)) f :=
    unpack (extend T (box m.unit)) (T.mu_eta_right A) rfl
  let p : C.Cell2 (C.comp1 f f) f :=
    unpack (extend T (box m.mult)) (extend_comp1 T m.endo m.endo) rfl
  have hu : box u = extend T (box m.unit) := box_unpack _ _ _
  have hp : box p = extend T (box m.mult) := box_unpack _ _ _
  have h : Laws horiz (ident f) (box u) (box p) := by
    rw [hu, hp, ← extend_id]
    apply (extend_laws_iff T m.unit m.mult).mp
    exact (kleisli_laws T m.unit m.mult).mpr ⟨m.unit_left, m.unit_right, m.assoc⟩
  have ht := (ordinary_laws u p).mp h
  refine makeEM T ⟨f, u, p, ht.1, ht.2.1, ht.2.2⟩ ?_ ?_ ?_
  · change AlgebraCell T (ident f)
    rw [← extend_id]
    exact extend_alg T _
  · change AlgebraCell T (box u)
    rw [hu]
    exact extend_alg T _
  · change AlgebraCell T (box p)
    rw [hp]
    exact extend_alg T _

private def backward {A : C.Obj} (n : EMFreeMonad T A) : KleisliMonad T A := by
  let s := n.monad
  have hAlg : AlgebraCell T (ident s.endo) := (alg_ident T).mpr n.endo_alg
  let f : C.Hom1 A (T.obj A) := C.comp1 s.endo (T.eta A)
  let u : C.Cell2 (T.eta A) f :=
    unpack (restrict T (box s.unit)) (C.comp1_id_left (T.eta A)) rfl
  let p : C.Cell2 (klComp1 T f f) f :=
    unpack (restrict T (box s.mult)) (restrict_comp1 T s.endo s.endo hAlg) rfl
  have hu : box u = restrict T (box s.unit) := box_unpack _ _ _
  have hp : box p = restrict T (box s.mult) := box_unpack _ _ _
  have h : Laws (khoriz T) (ident f) (box u) (box p) := by
    apply (extend_laws_iff T u p).mpr
    rw [hu, hp, ← restrict_id, extend_restrict T _ hAlg,
      extend_restrict T _ (em_unit_alg T n), extend_restrict T _ (em_mult_alg T n)]
    exact (ordinary_laws s.unit s.mult).mpr ⟨s.unit_left, s.unit_right, s.assoc⟩
  have ht := (kleisli_laws T u p).mp h
  exact ⟨f, u, p, ht.1, ht.2.1, ht.2.2⟩

private theorem kleisli_ext {A : C.Obj} {m n : KleisliMonad T A}
    (hu : box m.unit = box n.unit) (hp : box m.mult = box n.mult) : m = n := by
  cases m with
  | mk f u p hl hr ha =>
    cases n with
    | mk f' u' p' hl' hr' ha' =>
      have hf : f = f' := congrArg Box.dst hu
      subst f'
      have hu' : u = u' := box_eq_cell hu
      have hp' : p = p' := box_eq_cell hp
      subst u'
      subst p'
      rfl

private theorem monad_ext {A : C.Obj} {m n : MonadIn C A}
    (hu : box m.unit = box n.unit) (hp : box m.mult = box n.mult) : m = n := by
  cases m with
  | mk f u p hl hr ha =>
    cases n with
    | mk f' u' p' hl' hr' ha' =>
      have hf : f = f' := congrArg Box.dst hu
      subst f'
      have hu' : u = u' := box_eq_cell hu
      have hp' : p = p' := box_eq_cell hp
      subst u'
      subst p'
      rfl

private theorem em_ext {A : C.Obj} {m n : EMFreeMonad T A}
    (hu : box m.monad.unit = box n.monad.unit) (hp : box m.monad.mult = box n.monad.mult) :
    m = n := by
  have hn := monad_ext hu hp
  cases m
  cases n
  cases hn
  rfl

private theorem forward_unit {A : C.Obj} (m : KleisliMonad T A) :
    box (forward T m).monad.unit = extend T (box m.unit) :=
  box_unpack (extend T (box m.unit)) (T.mu_eta_right A) rfl

private theorem forward_mult {A : C.Obj} (m : KleisliMonad T A) :
    box (forward T m).monad.mult = extend T (box m.mult) :=
  box_unpack (extend T (box m.mult)) (extend_comp1 T m.endo m.endo) rfl

private theorem backward_unit {A : C.Obj} (n : EMFreeMonad T A) :
    box (backward T n).unit = restrict T (box n.monad.unit) :=
  box_unpack (restrict T (box n.monad.unit)) (C.comp1_id_left (T.eta A)) rfl

private theorem backward_mult {A : C.Obj} (n : EMFreeMonad T A) :
    box (backward T n).mult = restrict T (box n.monad.mult) :=
  box_unpack (restrict T (box n.monad.mult))
    (restrict_comp1 T n.monad.endo n.monad.endo ((alg_ident T).mpr n.endo_alg)) rfl

private def freeEquiv (A : C.Obj) : KleisliMonad T A ≃ EMFreeMonad T A where
  toFun := forward T
  invFun := backward T
  left_inv m := by
    apply kleisli_ext T
    · rw [backward_unit, forward_unit, restrict_extend]
    · rw [backward_mult, forward_mult, restrict_extend]
  right_inv n := by
    apply em_ext T
    · rw [forward_unit, backward_unit, extend_restrict T _ (em_unit_alg T n)]
    · rw [forward_mult, backward_mult, extend_restrict T _ (em_mult_alg T n)]


private def toCoarsening (A : PreordObj) (m : KleisliMonad downsetMonad A) :
    CoarseningPreorder A where
  rel x y := (m.endo.toFun y).mem x
  extends_le h := m.unit.down _ _ h
  rel_trans := by
    intro x y z hxy hyz
    apply m.mult.down z x
    exact ⟨m.endo.toFun y, ⟨y, hyz, fun _ h => h⟩, hxy⟩

private def fromCoarsening (A : PreordObj) (p : CoarseningPreorder A) :
    KleisliMonad downsetMonad A := by
  let f : MonotoneMap A (downsetObj A) :=
    { toFun := fun y =>
        { mem := fun x => p.rel x y
          down_closed := fun hxy hyz => p.rel_trans (p.extends_le hxy) hyz }
      monotone := fun hyz _ hxy => p.rel_trans hxy (p.extends_le hyz) }
  refine ⟨f, ⟨fun _ _ h => p.extends_le h⟩, ⟨?_⟩, ?_, ?_, ?_⟩
  · intro z x hx
    obtain ⟨U, ⟨y, hyz, hU⟩, hxU⟩ := hx
    exact p.rel_trans (hU x hxU) hyz
  all_goals apply Subsingleton.elim (α := PLift _)

private theorem downset_endo_ext (A : PreordObj) (m n : KleisliMonad downsetMonad A)
    (h : m.endo = n.endo) : m = n := by
  cases m with
  | mk f u p hl hr ha =>
    cases n with
    | mk g v q hl' hr' ha' =>
      change f = g at h
      subst g
      have hu : u = v := Subsingleton.elim (α := PLift _) _ _
      have hp : p = q := Subsingleton.elim (α := PLift _) _ _
      subst v
      subst q
      rfl

private def downsetEquiv (A : PreordObj) :
    KleisliMonad downsetMonad A ≃ CoarseningPreorder A where
  toFun := toCoarsening A
  invFun := fromCoarsening A
  left_inv m := by
    apply downset_endo_ext
    rfl
  right_inv p := by
    cases p
    rfl

end Mo303715
end OMA

open OMA.Mo303715 in
theorem OMA.solution : type_of% @OMA.S_mo_303715.main := by
  constructor
  · intro C T A
    exact ⟨freeEquiv T A, fun _ => rfl, fun _ => rfl⟩
  · intro A
    exact ⟨downsetEquiv A, fun _ _ _ => Iff.rfl⟩
