import OMAStatements.S_mo_26108

namespace OMA.P_mo_26108

open OMA.S_mo_26108

universe u

private lemma pair_comp (C : CartCat.{u}) {T' T X Y : C.Obj}
    (f : C.Hom T X) (g : C.Hom T Y) (h : C.Hom T' T) :
    C.comp (C.pair f g) h = C.pair (C.comp f h) (C.comp g h) := by
  have h1 : C.comp (C.fst X Y) (C.comp (C.pair f g) h) = C.comp f h := by
    rw [← C.comp_assoc, C.fst_pair]
  have h2 : C.comp (C.snd X Y) (C.comp (C.pair f g) h) = C.comp g h := by
    rw [← C.comp_assoc, C.snd_pair]
  rw [← h1, ← h2]
  exact (C.pair_unique (C.comp (C.pair f g) h)).symm

private lemma prodMap_pair (C : CartCat.{u}) {T X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (a : C.Hom T X₁) (b : C.Hom T X₂) :
    C.comp (prodMap C f g) (C.pair a b) = C.pair (C.comp f a) (C.comp g b) := by
  unfold prodMap
  rw [pair_comp, C.comp_assoc, C.fst_pair, C.comp_assoc, C.snd_pair]

private lemma prodMap_comp (C : CartCat.{u}) {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.Obj}
    (f₁ : C.Hom Y₁ Z₁) (g₁ : C.Hom X₁ Y₁) (f₂ : C.Hom Y₂ Z₂) (g₂ : C.Hom X₂ Y₂) :
    C.comp (prodMap C f₁ f₂) (prodMap C g₁ g₂) = prodMap C (C.comp f₁ g₁) (C.comp f₂ g₂) := by
  unfold prodMap
  rw [pair_comp, C.comp_assoc, C.fst_pair, C.comp_assoc, C.snd_pair, C.comp_assoc, C.comp_assoc]

private lemma swap_pair (C : CartCat.{u}) {T X Y : C.Obj}
    (a : C.Hom T X) (b : C.Hom T Y) :
    C.comp (swap C X Y) (C.pair a b) = C.pair b a := by
  unfold swap
  rw [pair_comp, C.snd_pair, C.fst_pair]

private lemma toTerm_comp (C : CartCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.toTerm Y) f = C.toTerm X :=
  C.toTerm_unique (C.comp (C.toTerm Y) f)

private lemma ord_add_zero {A : Type u} (R : OrdinaryCommRing A) (x : A) :
    R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private lemma ord_neg_add {A : Type u} (R : OrdinaryCommRing A) (x : A) :
    R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma ord_add_left_cancel {A : Type u} (R : OrdinaryCommRing A) {x y z : A}
    (h : R.add x y = R.add x z) : y = z := by
  have h1 : R.add (R.neg x) (R.add x y) = R.add (R.neg x) (R.add x z) := congrArg (R.add (R.neg x)) h
  rw [← R.add_assoc, ← R.add_assoc, ord_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private lemma ord_neg_neg {A : Type u} (R : OrdinaryCommRing A) (x : A) :
    R.neg (R.neg x) = x := by
  apply ord_add_left_cancel R (x := R.neg x)
  rw [R.add_neg, ord_neg_add]

private lemma ord_zero_mul {A : Type u} (R : OrdinaryCommRing A) (x : A) :
    R.mul R.zero x = R.zero := by
  apply ord_add_left_cancel R (x := R.mul R.zero x)
  rw [← R.right_distrib, R.zero_add, ord_add_zero]

private lemma ord_left_distrib {A : Type u} (R : OrdinaryCommRing A) (x y z : A) :
    R.mul x (R.add y z) = R.add (R.mul x y) (R.mul x z) := by
  rw [R.mul_comm, R.right_distrib, R.mul_comm y x, R.mul_comm z x]

private def ringAtOfObj (C : CartCat.{u}) {X : C.Obj} (R : CommRingObj C X) (T : C.Obj) :
    OrdinaryCommRing (C.Hom T X) where
  add f g := C.comp R.add (C.pair f g)
  zero := C.comp R.zero (C.toTerm T)
  neg f := C.comp R.neg f
  mul f g := C.comp R.mul (C.pair f g)
  one := C.comp R.one (C.toTerm T)
  add_assoc x y z := by
    have h := congrArg (fun k => C.comp k (C.pair (C.pair x y) z)) R.add_assoc
    rw [C.comp_assoc, prodMap_pair, C.id_comp] at h
    rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, C.fst_pair] at h
    rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair, C.snd_pair] at h
    exact h
  add_comm x y := by
    have h := congrArg (fun k => C.comp k (C.pair x y)) R.add_comm
    rw [C.comp_assoc, swap_pair] at h
    exact h.symm
  zero_add x := by
    have h := congrArg (fun k => C.comp k x) R.zero_add
    rw [C.comp_assoc, pair_comp, C.comp_assoc, toTerm_comp, C.id_comp] at h
    exact h
  add_neg x := by
    have h := congrArg (fun k => C.comp k x) R.add_neg
    rw [C.comp_assoc, pair_comp, C.id_comp, C.comp_assoc, toTerm_comp] at h
    exact h
  mul_assoc x y z := by
    have h := congrArg (fun k => C.comp k (C.pair (C.pair x y) z)) R.mul_assoc
    rw [C.comp_assoc, prodMap_pair, C.id_comp] at h
    rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, C.fst_pair] at h
    rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair, C.snd_pair] at h
    exact h
  mul_comm x y := by
    have h := congrArg (fun k => C.comp k (C.pair x y)) R.mul_comm
    rw [C.comp_assoc, swap_pair] at h
    exact h.symm
  one_mul x := by
    have h := congrArg (fun k => C.comp k x) R.one_mul
    rw [C.comp_assoc, pair_comp, C.comp_assoc, toTerm_comp, C.id_comp] at h
    exact h
  right_distrib x y z := by
    have h := congrArg (fun k => C.comp k (C.pair (C.pair x y) z)) R.right_distrib
    rw [C.comp_assoc, prodMap_pair, C.id_comp] at h
    rw [C.comp_assoc, pair_comp] at h
    rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, C.fst_pair, C.snd_pair] at h
    rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair, C.snd_pair] at h
    exact h

private def toNatRing (C : CartCat.{u}) (X : C.Obj) (R : CommRingObj C X) :
    NatCommRing C X where
  ringAt := ringAtOfObj C R
  precomp_add α f g := by
    dsimp only [ringAtOfObj]
    rw [C.comp_assoc, pair_comp]
  precomp_zero α := by
    dsimp only [ringAtOfObj]
    rw [C.comp_assoc, toTerm_comp]
  precomp_neg α f := by
    dsimp only [ringAtOfObj]
    rw [C.comp_assoc]
  precomp_mul α f g := by
    dsimp only [ringAtOfObj]
    rw [C.comp_assoc, pair_comp]
  precomp_one α := by
    dsimp only [ringAtOfObj]
    rw [C.comp_assoc, toTerm_comp]

private def ofNatRing (C : CartCat.{u}) (X : C.Obj) (N : NatCommRing C X) :
    CommRingObj C X where
  add := (N.ringAt (C.prod X X)).add (C.fst X X) (C.snd X X)
  zero := (N.ringAt C.term).zero
  neg := (N.ringAt X).neg (C.id X)
  mul := (N.ringAt (C.prod X X)).mul (C.fst X X) (C.snd X X)
  one := (N.ringAt C.term).one
  add_assoc := by
    rw [N.precomp_add, N.precomp_add]
    unfold prodMap
    rw [C.fst_pair, C.snd_pair, C.id_comp]
    rw [N.precomp_add, C.fst_pair, C.snd_pair]
    rw [N.precomp_add, C.fst_pair, C.snd_pair]
    exact (N.ringAt _).add_assoc _ _ _
  add_comm := by
    rw [N.precomp_add]
    unfold swap
    rw [C.fst_pair, C.snd_pair]
    exact (N.ringAt _).add_comm _ _
  zero_add := by
    rw [N.precomp_add, C.fst_pair, C.snd_pair, N.precomp_zero]
    exact (N.ringAt X).zero_add (C.id X)
  add_neg := by
    rw [N.precomp_add, C.fst_pair, C.snd_pair, N.precomp_zero]
    exact (N.ringAt X).add_neg (C.id X)
  mul_assoc := by
    rw [N.precomp_mul, N.precomp_mul]
    unfold prodMap
    rw [C.fst_pair, C.snd_pair, C.id_comp]
    rw [N.precomp_mul, C.fst_pair, C.snd_pair]
    rw [N.precomp_mul, C.fst_pair, C.snd_pair]
    exact (N.ringAt _).mul_assoc _ _ _
  mul_comm := by
    rw [N.precomp_mul]
    unfold swap
    rw [C.fst_pair, C.snd_pair]
    exact (N.ringAt _).mul_comm _ _
  one_mul := by
    rw [N.precomp_mul, C.fst_pair, C.snd_pair, N.precomp_one]
    exact (N.ringAt X).one_mul (C.id X)
  right_distrib := by
    rw [N.precomp_mul]
    unfold prodMap
    rw [C.fst_pair, C.snd_pair, C.id_comp, N.precomp_add]
    rw [N.precomp_add, C.fst_pair, C.snd_pair]
    rw [N.precomp_mul, C.fst_pair, C.snd_pair]
    rw [N.precomp_mul, C.fst_pair, C.snd_pair]
    exact (N.ringAt _).right_distrib _ _ _

private lemma ofNat_toNat (C : CartCat.{u}) (X : C.Obj) (R : CommRingObj C X) :
    ofNatRing C X (toNatRing C X R) = R := by
  have hpair_id : C.pair (C.fst X X) (C.snd X X) = C.id (C.prod X X) := by
    have h := C.pair_unique (C.id (C.prod X X))
    rw [C.comp_id, C.comp_id] at h
    exact h
  have hterm_id : C.toTerm C.term = C.id C.term :=
    (C.toTerm_unique (C.id C.term)).symm
  cases R
  dsimp only [ofNatRing, toNatRing, ringAtOfObj]
  congr 1
  · rw [hpair_id, C.comp_id]
  · rw [hterm_id, C.comp_id]
  · rw [C.comp_id]
  · rw [hpair_id, C.comp_id]
  · rw [hterm_id, C.comp_id]

private lemma toNat_ofNat (C : CartCat.{u}) (X : C.Obj) (N : NatCommRing C X) :
    toNatRing C X (ofNatRing C X N) = N := by
  cases N with
  | mk ringAt precomp_add precomp_zero precomp_neg precomp_mul precomp_one =>
    dsimp only [toNatRing, ofNatRing, ringAtOfObj]
    congr 1
    funext T
    have hring : ∀ (A : Type u) (r₁ r₂ : OrdinaryCommRing A),
        r₁.add = r₂.add → r₁.zero = r₂.zero → r₁.neg = r₂.neg →
        r₁.mul = r₂.mul → r₁.one = r₂.one → r₁ = r₂ := by
      intro A r₁ r₂ ha hz hn hm ho
      cases r₁; cases r₂; dsimp only at ha hz hn hm ho
      subst ha; subst hz; subst hn; subst hm; subst ho; rfl
    apply hring
    · funext f g
      show C.comp ((ringAt (C.prod X X)).add (C.fst X X) (C.snd X X)) (C.pair f g) = (ringAt T).add f g
      rw [precomp_add, C.fst_pair, C.snd_pair]
    · exact precomp_zero (C.toTerm T)
    · funext f
      show C.comp ((ringAt X).neg (C.id X)) f = (ringAt T).neg f
      rw [precomp_neg, C.id_comp]
    · funext f g
      show C.comp ((ringAt (C.prod X X)).mul (C.fst X X) (C.snd X X)) (C.pair f g) = (ringAt T).mul f g
      rw [precomp_mul, C.fst_pair, C.snd_pair]
    · exact precomp_one (C.toTerm T)

private lemma ring_zero_mul (C : CartCat.{u}) (X : C.Obj) (R : CommRingObj C X) :
    C.comp R.mul (C.pair (C.comp R.zero (C.toTerm X)) (C.id X)) =
      C.comp R.zero (C.toTerm X) :=
  ord_zero_mul (ringAtOfObj C R X) (C.id X)

private lemma ring_neg_neg (C : CartCat.{u}) (X : C.Obj) (R : CommRingObj C X) :
    C.comp R.neg R.neg = C.id X := by
  have h := ord_neg_neg (ringAtOfObj C R X) (C.id X)
  dsimp only [ringAtOfObj] at h
  rw [C.comp_id] at h
  exact h

private lemma ring_hopf_distrib (C : CartCat.{u}) (X : C.Obj) (R : CommRingObj C X) :
    HopfRingDistrib R := by
  unfold HopfRingDistrib
  dsimp only
  rw [R.right_distrib]
  congr 1
  unfold prodMap diag
  simp only [pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair, C.id_comp]

private def selfModule (C : CartCat.{u}) (X : C.Obj) (R : CommRingObj C X) :
    ModuleObj R X where
  add := R.add
  zero := R.zero
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_neg := R.add_neg
  smul_assoc := R.mul_assoc
  one_smul := R.one_mul
  smul_add := by
    have h := ord_left_distrib (ringAtOfObj C R (C.prod X (C.prod X X)))
      (C.fst X (C.prod X X))
      (C.comp (C.fst X X) (C.snd X (C.prod X X)))
      (C.comp (C.snd X X) (C.snd X (C.prod X X)))
    dsimp only [ringAtOfObj] at h
    have hp : C.pair (C.comp (C.fst X X) (C.snd X (C.prod X X)))
        (C.comp (C.snd X X) (C.snd X (C.prod X X))) = C.snd X (C.prod X X) :=
      C.pair_unique (C.snd X (C.prod X X))
    rw [hp] at h
    unfold prodMap
    rw [C.id_comp]
    exact h
  add_smul := R.right_distrib

private lemma eq_isMono (C : CartCat.{u}) {X Y : C.Obj} {f g : C.Hom X Y}
    (E : Equalizer C f g) : IsMono C E.inc := by
  intro T a b hab
  have hcond : C.comp f (C.comp E.inc a) = C.comp g (C.comp E.inc a) := by
    rw [← C.comp_assoc, E.condition, C.comp_assoc]
  have ha := E.uniq (C.comp E.inc a) hcond a rfl
  have hb := E.uniq (C.comp E.inc a) hcond b hab.symm
  rw [ha, hb]

private lemma ringHom_map_neg {C : CartCat.{u}} {X Y : C.Obj}
    {R : CommRingObj C X} {S : CommRingObj C Y} (φ : RingObjHom R S) :
    C.comp φ.toHom R.neg = C.comp S.neg φ.toHom := by
  apply ord_add_left_cancel (ringAtOfObj C S X) (x := φ.toHom)
  dsimp only [ringAtOfObj]
  have h1 : C.comp S.add (C.pair φ.toHom (C.comp φ.toHom R.neg)) =
      C.comp φ.toHom (C.comp R.add (C.pair (C.id X) R.neg)) := by
    rw [← C.comp_assoc, φ.map_add, C.comp_assoc, prodMap_pair, C.comp_id]
  rw [h1, R.add_neg, ← C.comp_assoc, φ.map_zero]
  exact (ringAtOfObj C S X).add_neg φ.toHom |>.symm

private def kernelIdeal (C : CartCat.{u}) {X Y : C.Obj}
    (R : CommRingObj C X) (S : CommRingObj C Y)
    (φ : RingObjHom R S) (E : Equalizer C φ.toHom (C.comp S.zero (C.toTerm X))) :
    IdealObj R E.obj E.inc :=
  have hmono : IsMono C E.inc := eq_isMono C E
  have hadd_cond :
      C.comp φ.toHom (C.comp R.add (prodMap C E.inc E.inc)) =
      C.comp (C.comp S.zero (C.toTerm X)) (C.comp R.add (prodMap C E.inc E.inc)) := by
    rw [← C.comp_assoc, φ.map_add, C.comp_assoc, prodMap_comp, E.condition]
    have hpm : prodMap C (C.comp (C.comp S.zero (C.toTerm X)) E.inc)
        (C.comp (C.comp S.zero (C.toTerm X)) E.inc) =
        C.pair (C.comp S.zero (C.toTerm (C.prod E.obj E.obj)))
               (C.comp S.zero (C.toTerm (C.prod E.obj E.obj))) := by
      unfold prodMap
      simp only [C.comp_assoc, toTerm_comp]
    rw [hpm, C.comp_assoc, toTerm_comp]
    exact (ringAtOfObj C S (C.prod E.obj E.obj)).zero_add (C.comp S.zero (C.toTerm (C.prod E.obj E.obj)))
  have hzero_cond :
      C.comp φ.toHom R.zero = C.comp (C.comp S.zero (C.toTerm X)) R.zero := by
    rw [φ.map_zero, C.comp_assoc, toTerm_comp]
    have htid : C.toTerm C.term = C.id C.term := (C.toTerm_unique (C.id C.term)).symm
    rw [htid, C.comp_id]
  have hneg_cond :
      C.comp φ.toHom (C.comp R.neg E.inc) =
      C.comp (C.comp S.zero (C.toTerm X)) (C.comp R.neg E.inc) := by
    rw [← C.comp_assoc, ringHom_map_neg φ, C.comp_assoc, E.condition, C.comp_assoc, toTerm_comp]
    have hnz : (ringAtOfObj C S E.obj).neg (ringAtOfObj C S E.obj).zero = (ringAtOfObj C S E.obj).zero := by
      apply ord_add_left_cancel (ringAtOfObj C S E.obj) (x := (ringAtOfObj C S E.obj).zero)
      rw [(ringAtOfObj C S E.obj).add_neg, (ringAtOfObj C S E.obj).zero_add]
    dsimp only [ringAtOfObj] at hnz
    rw [C.comp_assoc, toTerm_comp]
    exact hnz
  have hsmul_cond :
      C.comp φ.toHom (C.comp R.mul (prodMap C (C.id X) E.inc)) =
      C.comp (C.comp S.zero (C.toTerm X)) (C.comp R.mul (prodMap C (C.id X) E.inc)) := by
    rw [← C.comp_assoc, φ.map_mul, C.comp_assoc, prodMap_comp, C.comp_id, E.condition]
    have hpm : prodMap C φ.toHom (C.comp (C.comp S.zero (C.toTerm X)) E.inc) =
        C.pair (C.comp φ.toHom (C.fst X E.obj)) (C.comp S.zero (C.toTerm (C.prod X E.obj))) := by
      unfold prodMap
      simp only [C.comp_assoc, toTerm_comp]
    rw [hpm, C.comp_assoc, toTerm_comp]
    have hmz : (ringAtOfObj C S (C.prod X E.obj)).mul (C.comp φ.toHom (C.fst X E.obj))
        (ringAtOfObj C S (C.prod X E.obj)).zero = (ringAtOfObj C S (C.prod X E.obj)).zero := by
      rw [(ringAtOfObj C S (C.prod X E.obj)).mul_comm]
      exact ord_zero_mul (ringAtOfObj C S (C.prod X E.obj)) _
    exact hmz
  let addE := E.lift (C.comp R.add (prodMap C E.inc E.inc)) hadd_cond
  let zeroE := E.lift R.zero hzero_cond
  let negE := E.lift (C.comp R.neg E.inc) hneg_cond
  let smulE := E.lift (C.comp R.mul (prodMap C (C.id X) E.inc)) hsmul_cond
  have hinc_add : C.comp E.inc addE = C.comp R.add (prodMap C E.inc E.inc) := E.fac _ hadd_cond
  have hinc_zero : C.comp E.inc zeroE = R.zero := E.fac _ hzero_cond
  have hinc_neg : C.comp E.inc negE = C.comp R.neg E.inc := E.fac _ hneg_cond
  have hinc_smul : C.comp E.inc smulE = C.comp R.mul (prodMap C (C.id X) E.inc) := E.fac _ hsmul_cond
  { mod :=
      { add := addE
        zero := zeroE
        neg := negE
        smul := smulE
        add_assoc := by
          apply hmono
          have hinc_add' : ∀ {T} (u : C.Hom T (C.prod E.obj E.obj)),
              C.comp E.inc (C.comp addE u) = C.comp R.add (C.comp (prodMap C E.inc E.inc) u) :=
            fun u => by rw [← C.comp_assoc, hinc_add, C.comp_assoc]
          rw [hinc_add', prodMap_comp, hinc_add, C.comp_id]
          rw [hinc_add', prodMap_pair, hinc_add', prodMap_pair]
          unfold prodMap
          simp only [pair_comp, C.comp_assoc]
          exact (ringAtOfObj C R _).add_assoc _ _ _
        add_comm := by
          apply hmono
          rw [← C.comp_assoc, hinc_add, C.comp_assoc]
          unfold prodMap swap
          simp only [pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair]
          exact (ringAtOfObj C R _).add_comm _ _
        zero_add := by
          apply hmono
          rw [← C.comp_assoc, hinc_add, C.comp_assoc, prodMap_pair, ← C.comp_assoc, hinc_zero, C.comp_id]
          exact (ringAtOfObj C R E.obj).zero_add E.inc
        add_neg := by
          apply hmono
          rw [← C.comp_assoc, hinc_add, C.comp_assoc, prodMap_pair, C.comp_id, hinc_neg, ← C.comp_assoc, hinc_zero]
          exact (ringAtOfObj C R E.obj).add_neg E.inc
        smul_assoc := by
          apply hmono
          rw [← C.comp_assoc, hinc_smul, C.comp_assoc, prodMap_comp, C.id_comp, C.comp_id]
          rw [← C.comp_assoc, hinc_smul, C.comp_assoc, prodMap_pair, C.id_comp, ← C.comp_assoc, hinc_smul]
          unfold prodMap
          simp only [pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair, C.id_comp]
          have hp := C.pair_unique (C.fst (C.prod X X) E.obj)
          have h := (ringAtOfObj C R (C.prod (C.prod X X) E.obj)).mul_assoc
            (C.comp (C.fst X X) (C.fst (C.prod X X) E.obj))
            (C.comp (C.snd X X) (C.fst (C.prod X X) E.obj))
            (C.comp E.inc (C.snd (C.prod X X) E.obj))
          dsimp only [ringAtOfObj] at h
          rw [hp] at h
          exact h
        one_smul := by
          apply hmono
          rw [← C.comp_assoc, hinc_smul, C.comp_assoc, prodMap_pair, C.id_comp, C.comp_id]
          exact (ringAtOfObj C R E.obj).one_mul E.inc
        smul_add := by
          apply hmono
          rw [← C.comp_assoc, hinc_smul, C.comp_assoc, prodMap_comp, C.id_comp, hinc_add]
          rw [← C.comp_assoc, hinc_add, C.comp_assoc, prodMap_pair, ← C.comp_assoc, hinc_smul, ← C.comp_assoc, hinc_smul]
          unfold prodMap
          simp only [pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair, C.id_comp]
          exact ord_left_distrib (ringAtOfObj C R _) _ _ _
        add_smul := by
          apply hmono
          rw [← C.comp_assoc, hinc_smul, C.comp_assoc, prodMap_comp, C.id_comp, C.comp_id]
          rw [← C.comp_assoc, hinc_add, C.comp_assoc, prodMap_pair, ← C.comp_assoc, hinc_smul, ← C.comp_assoc, hinc_smul]
          unfold prodMap
          simp only [pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair, C.id_comp]
          have hp := C.pair_unique (C.fst (C.prod X X) E.obj)
          have h := (ringAtOfObj C R (C.prod (C.prod X X) E.obj)).right_distrib
            (C.comp (C.fst X X) (C.fst (C.prod X X) E.obj))
            (C.comp (C.snd X X) (C.fst (C.prod X X) E.obj))
            (C.comp E.inc (C.snd (C.prod X X) E.obj))
          dsimp only [ringAtOfObj] at h
          rw [hp] at h
          exact h }
    inc_mono := hmono
    inc_add := hinc_add
    inc_zero := hinc_zero
    inc_smul := hinc_smul }

private def compRingHom {C : CartCat.{u}} {X Y Z : C.Obj}
    {R : CommRingObj C X} {S : CommRingObj C Y} {T : CommRingObj C Z}
    (g : RingObjHom S T) (f : RingObjHom R S) : RingObjHom R T where
  toHom := C.comp g.toHom f.toHom
  map_add := by
    rw [C.comp_assoc, f.map_add, ← C.comp_assoc, g.map_add, C.comp_assoc]
    congr 1
    unfold prodMap
    rw [pair_comp, C.comp_assoc, C.fst_pair, C.comp_assoc, C.snd_pair]
    rw [C.comp_assoc, C.comp_assoc]
  map_zero := by rw [C.comp_assoc, f.map_zero, g.map_zero]
  map_mul := by
    rw [C.comp_assoc, f.map_mul, ← C.comp_assoc, g.map_mul, C.comp_assoc]
    congr 1
    unfold prodMap
    rw [pair_comp, C.comp_assoc, C.fst_pair, C.comp_assoc, C.snd_pair]
    rw [C.comp_assoc, C.comp_assoc]
  map_one := by rw [C.comp_assoc, f.map_one, g.map_one]

private def idRingHom {C : CartCat.{u}} {X : C.Obj} (R : CommRingObj C X) :
    RingObjHom R R where
  toHom := C.id X
  map_add := by
    rw [C.id_comp]
    have hpm : prodMap C (C.id X) (C.id X) = C.id (C.prod X X) := by
      unfold prodMap
      rw [C.id_comp, C.id_comp]
      have h := C.pair_unique (C.id (C.prod X X))
      rw [C.comp_id, C.comp_id] at h
      exact h
    rw [hpm, C.comp_id]
  map_zero := C.id_comp R.zero
  map_mul := by
    rw [C.id_comp]
    have hpm : prodMap C (C.id X) (C.id X) = C.id (C.prod X X) := by
      unfold prodMap
      rw [C.id_comp, C.id_comp]
      have h := C.pair_unique (C.id (C.prod X X))
      rw [C.comp_id, C.comp_id] at h
      exact h
    rw [hpm, C.comp_id]
  map_one := C.id_comp R.one

private lemma localization_unique_iso (C : CartCat.{u}) {X : C.Obj} (R : CommRingObj C X)
    (U : ∀ {T : C.Obj}, C.Hom T X → Prop) (L₁ L₂ : Localization R U) :
    ∃ (f : RingObjHom L₁.target L₂.target) (g : RingObjHom L₂.target L₁.target),
      C.comp g.toHom f.toHom = C.id L₁.targetObj ∧
      C.comp f.toHom g.toHom = C.id L₂.targetObj := by
  let f := L₁.desc L₂.target L₂.toLoc L₂.inverts
  let g := L₂.desc L₁.target L₁.toLoc L₁.inverts
  refine ⟨f, g, ?_, ?_⟩
  · have hgf : C.comp (compRingHom g f).toHom L₁.toLoc.toHom = L₁.toLoc.toHom := by
      dsimp only [compRingHom]
      rw [C.comp_assoc, L₁.desc_comp, L₂.desc_comp]
    have hid : C.comp (idRingHom L₁.target).toHom L₁.toLoc.toHom = L₁.toLoc.toHom :=
      C.id_comp L₁.toLoc.toHom
    have h1 := L₁.desc_uniq L₁.target L₁.toLoc L₁.inverts (compRingHom g f) hgf
    have h2 := L₁.desc_uniq L₁.target L₁.toLoc L₁.inverts (idRingHom L₁.target) hid
    exact h1.trans h2.symm
  · have hfg : C.comp (compRingHom f g).toHom L₂.toLoc.toHom = L₂.toLoc.toHom := by
      dsimp only [compRingHom]
      rw [C.comp_assoc, L₂.desc_comp, L₁.desc_comp]
    have hid : C.comp (idRingHom L₂.target).toHom L₂.toLoc.toHom = L₂.toLoc.toHom :=
      C.id_comp L₂.toLoc.toHom
    have h1 := L₂.desc_uniq L₂.target L₂.toLoc L₂.inverts (compRingHom f g) hfg
    have h2 := L₂.desc_uniq L₂.target L₂.toLoc L₂.inverts (idRingHom L₂.target) hid
    exact h1.trans h2.symm

private def intRingObj : CommRingObj typeCartCat Int where
  add := ⟨fun p => p.1 + p.2⟩
  zero := ⟨fun _ => 0⟩
  neg := ⟨fun x => -x⟩
  mul := ⟨fun p => p.1 * p.2⟩
  one := ⟨fun _ => 1⟩
  add_assoc := by
    apply congrArg ULift.up
    funext ⟨⟨a, b⟩, c⟩
    exact Int.add_assoc a b c
  add_comm := by
    apply congrArg ULift.up
    funext ⟨a, b⟩
    exact Int.add_comm b a
  zero_add := by
    apply congrArg ULift.up
    funext a
    exact Int.zero_add a
  add_neg := by
    apply congrArg ULift.up
    funext a
    exact Int.add_right_neg a
  mul_assoc := by
    apply congrArg ULift.up
    funext ⟨⟨a, b⟩, c⟩
    exact Int.mul_assoc a b c
  mul_comm := by
    apply congrArg ULift.up
    funext ⟨a, b⟩
    exact Int.mul_comm b a
  one_mul := by
    apply congrArg ULift.up
    funext a
    exact Int.one_mul a
  right_distrib := by
    apply congrArg ULift.up
    funext ⟨⟨a, b⟩, c⟩
    exact Int.add_mul a b c

end OMA.P_mo_26108

theorem OMA.solution : type_of% @OMA.S_mo_26108.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C X R
    exact ⟨OMA.P_mo_26108.ring_zero_mul C X R,
      OMA.P_mo_26108.ring_neg_neg C X R,
      OMA.P_mo_26108.ring_hopf_distrib C X R⟩
  · intro C X
    exact ⟨OMA.P_mo_26108.toNatRing C X,
      OMA.P_mo_26108.ofNatRing C X,
      OMA.P_mo_26108.ofNat_toNat C X,
      OMA.P_mo_26108.toNat_ofNat C X⟩
  · intro C X R
    exact ⟨OMA.P_mo_26108.selfModule C X R, rfl⟩
  · intro C X Y R S φ E
    exact ⟨OMA.P_mo_26108.kernelIdeal C R S φ E⟩
  · intro C X R U L₁ L₂
    exact OMA.P_mo_26108.localization_unique_iso C R U L₁ L₂
  · exact ⟨OMA.P_mo_26108.intRingObj⟩
