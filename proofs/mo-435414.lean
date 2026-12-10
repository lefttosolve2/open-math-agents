import OMAStatements.S_mo_435414
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Logic.Equiv.Defs

-- Crux:
-- ∀ (P Q : ChainComplex) (f : ChainMap P Q),
--   IsBoundedBelowProjective P → IsAcyclic Q →
--   ChainHomotopy f (ChainMap.zero P Q)

namespace OMA.S_mo_435414

private abbrev groupOf (A : AbGroup) : AddCommGroup A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg with
    add_comm := A.add_comm }

private abbrev asHom {A B : AbGroup} (f : AbHom A B) :
    @AddMonoidHom A.Carrier B.Carrier (groupOf A).toAddZeroClass.toAddZero (groupOf B).toAddZeroClass.toAddZero :=
  letI := groupOf A
  letI := groupOf B
  AddMonoidHom.mk' f.toFun f.map_add

private theorem homZero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  letI := groupOf A
  letI := groupOf B
  exact (asHom f).map_zero

private theorem homNeg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  letI := groupOf A
  letI := groupOf B
  exact (asHom f).map_neg x

private theorem addZero (A : AbGroup) (x : A.Carrier) : A.add x A.zero = x := by
  letI := groupOf A
  exact add_zero x

private theorem negZero (A : AbGroup) : A.neg A.zero = A.zero := by
  letI := groupOf A
  exact neg_zero

private theorem addNeg (A : AbGroup) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  letI := groupOf A
  exact add_neg_cancel x

private theorem subAdd (A : AbGroup) (x y : A.Carrier) :
    A.add (A.add x (A.neg y)) y = x := by
  rw [A.add_assoc, A.add_left_neg, addZero]

private theorem homExt {A B : AbGroup} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private def castHom (X : ChainComplex) {i j : Int} (e : i = j) :
    AbHom (X.obj i) (X.obj j) := by
  subst j
  exact AbHom.id _

private theorem castHom_apply (X : ChainComplex) {i j : Int} (e : i = j)
    (x : (X.obj i).Carrier) :
    (castHom X e).toFun x = cast (congrArg (fun k => (X.obj k).Carrier) e) x := by
  cases e
  rfl

private theorem castHom_d (X : ChainComplex) {i j : Int} (e : i = j)
    (x : (X.obj i).Carrier) :
    (X.d j).toFun ((castHom X e).toFun x) =
      (castHom X (congrArg (· - 1) e)).toFun ((X.d i).toFun x) := by
  cases e
  rfl

private theorem castHom_f {X Y : ChainComplex} (f : ChainMap X Y)
    {i j : Int} (e : i = j) (x : (X.obj i).Carrier) :
    (f.f j).toFun ((castHom X e).toFun x) =
      (castHom Y e).toFun ((f.f i).toFun x) := by
  cases e
  rfl

private theorem castHom_h {X Y : ChainComplex}
    (h : ∀ n : Int, AbHom (X.obj n) (Y.obj (n + 1)))
    {i j : Int} (e : i = j) (x : (X.obj i).Carrier) :
    (h j).toFun ((castHom X e).toFun x) =
      (castHom Y (congrArg (· + 1) e)).toFun ((h i).toFun x) := by
  cases e
  rfl

private def upD (X : ChainComplex) (n : Int) : AbHom (X.obj (n + 1)) (X.obj n) :=
  AbHom.comp (castHom X (by omega : n + 1 - 1 = n)) (X.d (n + 1))

private theorem upD_apply (X : ChainComplex) (n : Int) (x : (X.obj (n + 1)).Carrier) :
    (upD X n).toFun x =
      cast (congrArg (fun k => (X.obj k).Carrier) (by omega : n + 1 - 1 = n))
        ((X.d (n + 1)).toFun x) := castHom_apply _ _ _

private theorem upD_sq (X : ChainComplex) (n : Int) (x : (X.obj (n + 1 + 1)).Carrier) :
    (upD X n).toFun ((upD X (n + 1)).toFun x) = (X.obj n).zero := by
  simp only [upD, AbHom.comp, castHom_d, X.d_comp_d, homZero]

private theorem upD_comm {X Y : ChainComplex} (f : ChainMap X Y)
    (n : Int) (x : (X.obj (n + 1)).Carrier) :
    (upD Y n).toFun ((f.f (n + 1)).toFun x) =
      (f.f n).toFun ((upD X n).toFun x) := by
  simp only [upD, AbHom.comp, f.comm, castHom_f]

private theorem cycle_of_upD_zero (X : ChainComplex) (n : Int)
    (x : (X.obj (n + 1)).Carrier) (h : (upD X n).toFun x = (X.obj n).zero) :
    IsCycle X (n + 1) x := by
  rw [upD_apply] at h
  rw [← homZero (castHom X (by omega : n + 1 - 1 = n)), castHom_apply] at h
  change (X.d (n + 1)).toFun x = _
  exact eq_of_heq ((cast_heq _ _).symm.trans (heq_of_eq h) |>.trans (cast_heq _ _))

private def kernelGroup {A B : AbGroup} (f : AbHom A B) : AbGroup where
  Carrier := {a : A.Carrier // f.toFun a = B.zero}
  zero := ⟨A.zero, homZero f⟩
  add x y := ⟨A.add x.val y.val, by rw [f.map_add, x.property, y.property, B.zero_add]⟩
  neg x := ⟨A.neg x.val, by rw [homNeg, x.property, negZero]⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (A.zero_add x.val)
  add_comm x y := Subtype.ext (A.add_comm x.val y.val)
  add_left_neg x := Subtype.ext (A.add_left_neg x.val)

private def toKernel {A B C : AbGroup} {f : AbHom B C} (g : AbHom A B)
    (h : ∀ x, f.toFun (g.toFun x) = C.zero) : AbHom A (kernelGroup f) :=
  ⟨fun x => ⟨g.toFun x, h x⟩, fun x y => Subtype.ext (g.map_add x y)⟩

private theorem liftStep {P Q : ChainComplex} (f : ChainMap P Q)
    (hP : ∀ n, IsProjective (P.obj n)) (hQ : IsAcyclic Q) (n : Int)
    (h : AbHom (P.obj n) (Q.obj (n + 1)))
    (hh : ∀ x, (upD Q n).toFun (h.toFun ((upD P n).toFun x)) =
      (f.f n).toFun ((upD P n).toFun x)) :
    ∃ k : AbHom (P.obj (n + 1)) (Q.obj (n + 1 + 1)), ∀ x,
      (f.f (n + 1)).toFun x =
        (Q.obj (n + 1)).add ((upD Q (n + 1)).toFun (k.toFun x))
          (h.toFun ((upD P n).toFun x)) := by
  let p := toKernel (upD Q (n + 1)) (upD_sq Q n)
  let r := AbHom.add (f.f (n + 1)) (AbHom.neg (AbHom.comp h (upD P n)))
  have hr (x : (P.obj (n + 1)).Carrier) :
      (upD Q n).toFun (r.toFun x) = (Q.obj n).zero := by
    simp only [r, AbHom.add, AbHom.neg, AbHom.comp, AbHom.map_add, homNeg, upD_comm, hh, addNeg]
  obtain ⟨k, hk⟩ := hP (n + 1) _ _ p (toKernel r hr) (by
    intro z
    obtain ⟨w, hw⟩ := hQ (n + 1) z.val (cycle_of_upD_zero Q n z.val z.property)
    refine ⟨w, Subtype.ext ?_⟩
    change (upD Q (n + 1)).toFun w = z.val
    simpa only [upD_apply] using hw)
  refine ⟨k, fun x => ?_⟩
  have hx : (upD Q (n + 1)).toFun (k.toFun x) = r.toFun x :=
    congrArg Subtype.val (hk x)
  rw [hx]
  exact (subAdd _ _ _).symm

private def LiftValid {P Q : ChainComplex} (f : ChainMap P Q) (n : Int)
    (h : AbHom (P.obj n) (Q.obj (n + 1))) : Prop :=
  ∀ x, (upD Q n).toFun (h.toFun ((upD P n).toFun x)) =
    (f.f n).toFun ((upD P n).toFun x)

private def stageDegree : Nat → Int
  | 0 => -1
  | k + 1 => stageDegree k + 1

private theorem stageDegree_eq (k : Nat) : stageDegree k = (k : Int) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change stageDegree k + 1 = (↑(k + 1) : Int) - 1
    rw [ih]
    omega

private noncomputable def liftStages {P Q : ChainComplex} (f : ChainMap P Q)
    (hP : IsBoundedBelowProjective P) (hQ : IsAcyclic Q) :
    ∀ k : Nat, {h : AbHom (P.obj (stageDegree k)) (Q.obj (stageDegree k + 1)) //
      LiftValid f (stageDegree k) h}
  | 0 => ⟨AbHom.zero _ _, by
      intro x
      change (upD Q (-1)).toFun (Q.obj (-1 + 1)).zero =
        (f.f (-1)).toFun ((upD P (-1)).toFun x)
      rw [homZero, hP.1 (-1) (by omega) ((upD P (-1)).toFun x), homZero]⟩
  | k + 1 =>
    let prev := liftStages f hP hQ k
    let ex := liftStep f hP.2 hQ (stageDegree k) prev.val prev.property
    ⟨Classical.choose ex, by
      intro x
      have eqn := Classical.choose_spec ex ((upD P (stageDegree k + 1)).toFun x)
      rw [upD_sq P (stageDegree k) x, homZero, addZero] at eqn
      exact eqn.symm⟩

private theorem liftStages_eq {P Q : ChainComplex} (f : ChainMap P Q)
    (hP : IsBoundedBelowProjective P) (hQ : IsAcyclic Q) (k : Nat)
    (x : (P.obj (stageDegree k + 1)).Carrier) :
    (f.f (stageDegree k + 1)).toFun x =
      (Q.obj (stageDegree k + 1)).add
        ((upD Q (stageDegree k + 1)).toFun ((liftStages f hP hQ (k + 1)).val.toFun x))
        ((liftStages f hP hQ k).val.toFun ((upD P (stageDegree k)).toFun x)) := by
  exact Classical.choose_spec
    (liftStep f hP.2 hQ (stageDegree k) (liftStages f hP hQ k).val
      (liftStages f hP hQ k).property) x

private noncomputable def extendStages {T : Int → Type} (h : ∀ k, T (stageDegree k))
    (z : ∀ n, T n) (n : Int) : T n :=
  if hn : -1 ≤ n then
    cast (congrArg T (show stageDegree (n + 1).toNat = n by
      rw [stageDegree_eq]
      omega)) (h (n + 1).toNat)
  else z n

private theorem stage_cast {T : Int → Type} (h : ∀ k, T (stageDegree k)) {j k : Nat}
    (e : stageDegree j = stageDegree k) (hj : j = k) :
    cast (congrArg T e) (h j) = h k := by
  subst j
  rfl

private theorem extendStages_at {T : Int → Type} (h : ∀ k, T (stageDegree k))
    (z : ∀ n, T n) (k : Nat) : extendStages h z (stageDegree k) = h k := by
  rw [extendStages, dif_pos (by rw [stageDegree_eq]; omega)]
  exact stage_cast h (by simp only [stageDegree_eq]; omega) (by rw [stageDegree_eq]; omega)

private theorem nullHomotopy (P Q : ChainComplex) (f : ChainMap P Q)
    (hP : IsBoundedBelowProjective P) (hQ : IsAcyclic Q) :
    ChainHomotopy f (ChainMap.zero P Q) := by
  let h : ∀ n : Int, AbHom (P.obj n) (Q.obj (n + 1)) :=
    extendStages (fun k => (liftStages f hP hQ k).val) (fun _ => AbHom.zero _ _)
  have hs (k : Nat) : h (stageDegree k) = (liftStages f hP hQ k).val := extendStages_at _ _ _
  have eqn (n : Int) (x : (P.obj (n + 1)).Carrier) :
      (f.f (n + 1)).toFun x = (Q.obj (n + 1)).add
        ((upD Q (n + 1)).toFun ((h (n + 1)).toFun x))
        ((h n).toFun ((upD P n).toFun x)) := by
    by_cases hn : -1 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, stageDegree k = n :=
        ⟨(n + 1).toNat, by rw [stageDegree_eq]; omega⟩
      change (f.f (stageDegree (k + 1))).toFun x = (Q.obj (stageDegree (k + 1))).add
        ((upD Q (stageDegree (k + 1))).toFun ((h (stageDegree (k + 1))).toFun x))
        ((h (stageDegree k)).toFun ((upD P (stageDegree k)).toFun x))
      rw [hs, hs]
      exact liftStages_eq f hP hQ k x
    · rw [hP.1 (n + 1) (by omega) x, homZero, homZero, homZero, homZero, homZero,
        (Q.obj (n + 1)).zero_add]
  refine ⟨h, fun j => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : Int, n + 1 = j := ⟨j - 1, by omega⟩
  intro x
  have lower := castHom_h h (show n + 1 - 1 = n by omega) ((P.d (n + 1)).toFun x)
  rw [castHom_apply, castHom_apply] at lower
  simpa only [ChainMap.zero, AbHom.zero, negZero, addZero, upD_apply, lower] using eqn n x

private theorem contractible (P : ChainComplex)
    (hP : IsBoundedBelowProjective P) (hA : IsAcyclic P) :
    ChainHomotopyEquiv P zeroComplex := by
  refine ⟨ChainMap.zero P zeroComplex, ChainMap.zero zeroComplex P, ?_, ?_⟩
  · obtain ⟨h, hh⟩ := nullHomotopy P P (ChainMap.id P) hP hA
    refine ⟨fun n => AbHom.neg (h n), fun n x => ?_⟩
    change (P.obj n).add (P.obj n).zero ((P.obj n).neg x) = _
    rw [(P.obj n).zero_add]
    let u := upD P n
    let v := castHom P (by omega : n - 1 + 1 = n)
    have hx : x = (P.obj n).add (u.toFun ((h n).toFun x))
        (v.toFun ((h (n - 1)).toFun ((P.d n).toFun x))) := by
      simpa only [u, v, upD_apply, castHom_apply, ChainMap.id, AbHom.id, ChainMap.zero,
        AbHom.zero, negZero, addZero] using hh n x
    have hy : (P.obj n).neg x =
        (P.obj n).add (u.toFun ((P.obj (n + 1)).neg ((h n).toFun x)))
          (v.toFun ((P.obj (n - 1 + 1)).neg ((h (n - 1)).toFun ((P.d n).toFun x)))) := by
      rw [homNeg, homNeg]
      have hadd (a b : (P.obj n).Carrier) :
          (P.obj n).neg ((P.obj n).add a b) =
            (P.obj n).add ((P.obj n).neg a) ((P.obj n).neg b) := by
        letI := groupOf (P.obj n)
        exact (neg_add_rev a b).trans (add_comm _ _)
      exact (congrArg (P.obj n).neg hx).trans (hadd _ _)
    simpa only [u, v, upD_apply, castHom_apply, AbHom.neg] using hy
  · refine ⟨fun n => AbHom.zero _ _, fun n x => ?_⟩
    exact Subsingleton.elim (α := Unit) _ _


private def mapCycle {X Y : ChainComplex} (f : ChainMap X Y) (n : Int)
    (x : {z : (X.obj n).Carrier // IsCycle X n z}) :
    {z : (Y.obj n).Carrier // IsCycle Y n z} :=
  ⟨(f.f n).toFun x.val, by
    change (Y.d n).toFun ((f.f n).toFun x.val) = _
    rw [f.comm, x.property, homZero]⟩

private def homologyMap {X Y : ChainComplex} (f : ChainMap X Y) (n : Int) :
    Homology X n → Homology Y n :=
  Quot.lift (fun x => Quot.mk _ (mapCycle f n x)) (by
    intro x y hxy
    obtain ⟨w, hw⟩ := hxy
    apply Quot.sound
    refine ⟨(f.f (n + 1)).toFun w, ?_⟩
    change (Y.obj n).add ((f.f n).toFun x.val) ((Y.obj n).neg ((f.f n).toFun y.val)) = _
    rw [← upD_apply, upD_comm, ← homNeg, ← AbHom.map_add, hw, upD_apply])

private theorem homotopicClasses {X Y : ChainComplex} {f g : ChainMap X Y}
    (hfg : ChainHomotopy f g) (n : Int)
    (x : {z : (X.obj n).Carrier // IsCycle X n z}) :
    Quot.mk (Homologous Y n) (mapCycle f n x) = Quot.mk _ (mapCycle g n x) := by
  obtain ⟨h, hh⟩ := hfg
  apply Quot.sound
  refine ⟨(h n).toFun x.val, ?_⟩
  have hx : (Y.obj n).add ((f.f n).toFun x.val) ((Y.obj n).neg ((g.f n).toFun x.val)) =
      (Y.obj n).add ((upD Y n).toFun ((h n).toFun x.val))
        ((castHom Y (by omega : n - 1 + 1 = n)).toFun
          ((h (n - 1)).toFun ((X.d n).toFun x.val))) := by
    simpa only [upD_apply, castHom_apply] using hh n x.val
  rw [x.property, homZero, homZero, addZero] at hx
  simpa only [mapCycle, upD_apply] using hx

private theorem homotopyHomology (X Y : ChainComplex)
    (he : ChainHomotopyEquiv X Y) (n : Int) : Nonempty (HomologyIso X Y n) := by
  obtain ⟨f, g, hf, hg⟩ := he
  refine ⟨⟨homologyMap f n, homologyMap g n, ?_, ?_⟩⟩
  · refine Quot.ind fun x => ?_
    exact homotopicClasses hf n x
  · refine Quot.ind fun y => ?_
    exact homotopicClasses hg n y

private def mapChain (F : AddFunctor) {X Y : ChainComplex} (f : ChainMap X Y) :
    ChainMap (applyFunctor F X) (applyFunctor F Y) where
  f n := F.map (f.f n)
  comm n x := by
    change (F.obj (X.obj n)).Carrier at x
    change (F.map (Y.d n)).toFun ((F.map (f.f n)).toFun x) =
      (F.map (f.f (n - 1))).toFun ((F.map (X.d n)).toFun x)
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg (fun a => (F.map a).toFun x) (homExt (f.comm n))

private theorem chainExt {X Y : ChainComplex} {f g : ChainMap X Y}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun n => homExt (h n)

private theorem mapChain_id (F : AddFunctor) (X : ChainComplex) :
    mapChain F (ChainMap.id X) = ChainMap.id (applyFunctor F X) :=
  chainExt (fun n x => F.map_id (X.obj n) x)

private theorem mapChain_comp (F : AddFunctor) {X Y Z : ChainComplex}
    (g : ChainMap Y Z) (f : ChainMap X Y) :
    mapChain F (ChainMap.comp g f) = ChainMap.comp (mapChain F g) (mapChain F f) :=
  chainExt (fun n => F.map_comp (g.f n) (f.f n))

private theorem mapCastHom (F : AddFunctor) (X : ChainComplex) {i j : Int} (e : i = j) :
    F.map (castHom X e) = castHom (applyFunctor F X) e := by
  cases e
  exact homExt (F.map_id (X.obj i))

private theorem mapHomotopy (F : AddFunctor) {X Y : ChainComplex} {f g : ChainMap X Y}
    (hfg : ChainHomotopy f g) : ChainHomotopy (mapChain F f) (mapChain F g) := by
  obtain ⟨h, hh⟩ := hfg
  refine ⟨fun n => F.map (h n), fun n x => ?_⟩
  change (F.obj (X.obj n)).Carrier at x
  have eqn :
      AbHom.add (f.f n) (AbHom.neg (g.f n)) =
        AbHom.add
          (AbHom.comp (castHom Y (by omega : n + 1 - 1 = n))
            (AbHom.comp (Y.d (n + 1)) (h n)))
          (AbHom.comp (castHom Y (by omega : n - 1 + 1 = n))
            (AbHom.comp (h (n - 1)) (X.d n))) := by
    apply homExt
    intro y
    simpa only [AbHom.add, AbHom.neg, AbHom.comp, castHom_apply] using hh n y
  have hx := congrArg (fun a => (F.map a).toFun x) eqn
  simpa only [F.map_add, F.map_neg, F.map_comp, mapCastHom, castHom_apply,
    mapChain, applyFunctor] using hx

private theorem functorInvariance (F : AddFunctor) (X Y : ChainComplex)
    (h : ChainHomotopyEquiv X Y) :
    ChainHomotopyEquiv (applyFunctor F X) (applyFunctor F Y) := by
  obtain ⟨f, g, hf, hg⟩ := h
  refine ⟨mapChain F f, mapChain F g, ?_, ?_⟩
  · simpa only [mapChain_comp, mapChain_id] using mapHomotopy F hf
  · simpa only [mapChain_comp, mapChain_id] using mapHomotopy F hg


private theorem intProjective : IsProjective intAbGroup := by
  intro A B p f hp
  obtain ⟨a, ha⟩ := hp (f.toFun (1 : Int))
  letI := groupOf A
  letI := groupOf B
  let fInt : ℤ →+ B.Carrier := AddMonoidHom.mk' f.toFun f.map_add
  refine ⟨⟨fun (n : Int) => n • a, fun x y => add_zsmul a x y⟩, fun (n : Int) => ?_⟩
  change (asHom p) (n • a) = fInt n
  rw [map_zsmul]
  change n • p.toFun a = fInt n
  rw [ha]
  have hn : n • (1 : ℤ) = n := by simp
  exact (fInt.map_zsmul n 1).symm.trans (congrArg fInt hn)

private theorem intDoubleZero (x : Int) (h : x + x = 0) : x = 0 := by omega

private theorem intDoubleEven (x : Int) : (x + x) % 2 ≠ 1 := by omega

private def parity : AbHom intAbGroup zmod2AbGroup where
  toFun (x : Int) := decide (x % 2 = 1)
  map_add (x y : Int) := by
    change decide ((x + y) % 2 = 1) = xor (decide (x % 2 = 1)) (decide (y % 2 = 1))
    by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1
    · have h : (x + y) % 2 ≠ 1 := by omega
      simp [hx, hy, h]
    · have h : (x + y) % 2 = 1 := by omega
      simp [hx, hy, h]
    · have h : (x + y) % 2 = 1 := by omega
      simp [hx, hy, h]
    · have h : (x + y) % 2 ≠ 1 := by omega
      simp [hx, hy, h]

private theorem zmodTwoNotProjective : ¬ IsProjective zmod2AbGroup := by
  intro h
  obtain ⟨g, hg⟩ := h intAbGroup zmod2AbGroup parity (AbHom.id _) (by
    intro b
    change Bool at b
    cases b
    · exact ⟨(0 : Int), rfl⟩
    · exact ⟨(1 : Int), rfl⟩)
  have hAdd := g.map_add true true
  change g.toFun false = Int.add (g.toFun true) (g.toFun true) at hAdd
  have hZero := homZero g
  change g.toFun false = (0 : Int) at hZero
  have ht : g.toFun true = (0 : Int) := intDoubleZero _ (hAdd.symm.trans hZero)
  have ht' := hg true
  rw [ht] at ht'
  exact Bool.noConfusion ht'

private def homologyTo {X : ChainComplex} {n : Int} {A : AbGroup}
    (f : AbHom (X.obj n) A)
    (hf : ∀ w, f.toFun ((upD X n).toFun w) = A.zero) : Homology X n → A.Carrier :=
  Quot.lift (fun x => f.toFun x.val) (by
    intro x y hxy
    obtain ⟨w, hw⟩ := hxy
    rw [← upD_apply] at hw
    have h := congrArg f.toFun hw
    rw [f.map_add, homNeg, hf] at h
    rw [← subAdd A (f.toFun x.val) (f.toFun y.val), h, A.zero_add])

private def degreeWithZeroDifferentials (X : ChainComplex) (n : Int)
    (hc : ∀ x, IsCycle X n x) (hd : ∀ w, (upD X n).toFun w = (X.obj n).zero) :
    Homology X n ≃ (X.obj n).Carrier where
  toFun := homologyTo (AbHom.id _) hd
  invFun x := Quot.mk _ ⟨x, hc x⟩
  left_inv := Quot.ind fun _ => rfl
  right_inv _ := rfl

private def homologyZero (X : ChainComplex) (n : Int) : Homology X n :=
  Quot.mk _ ⟨(X.obj n).zero, homZero (X.d n)⟩

private theorem subsingletonHomology (X : ChainComplex) (n : Int)
    (hz : ∀ x, IsCycle X n x → x = (X.obj n).zero) : Subsingleton (Homology X n) := by
  have h (a : Homology X n) : a = homologyZero X n := by
    refine Quot.ind (β := fun b : Homology X n => b = homologyZero X n) (fun x => ?_) a
    exact congrArg (Quot.mk _) (Subtype.ext (hz x.val x.property))
  exact ⟨fun a b => (h a).trans (h b).symm⟩

private theorem zeroGroupTrivial {A : AbGroup} (hA : A = zeroAbGroup) (x : A.Carrier) :
    x = A.zero := by
  subst A
  exact Subsingleton.elim (α := Unit) _ _

private theorem resObjOther (n : Int) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    resZ2Obj n = zeroAbGroup := by
  unfold resZ2Obj
  split
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · rfl

private theorem concObjOther (n : Int) (h0 : n ≠ 0) : concZ2Complex.obj n = zeroAbGroup := by
  dsimp only [concZ2Complex]
  split
  · exact (h0 rfl).elim
  · rfl

private theorem resHomologyOther (n : Int) (h0 : n ≠ 0) :
    Subsingleton (Homology resZ2Complex n) := by
  refine subsingletonHomology _ _ (fun x hx => ?_)
  by_cases h1 : n = 1
  · subst n
    change Int.add x x = (0 : Int) at hx
    exact intDoubleZero _ hx
  · exact zeroGroupTrivial (resObjOther n h0 h1) x

private theorem concHomologyOther (n : Int) (h0 : n ≠ 0) :
    Subsingleton (Homology concZ2Complex n) :=
  subsingletonHomology _ _ (fun x _ => zeroGroupTrivial (concObjOther n h0) x)

private def parityRep : Bool → Int
  | false => 0
  | true => 1

private theorem parityDifference (x : Int) :
    let r := parityRep (decide (x % 2 = 1))
    r + -x = (r - x) / 2 + (r - x) / 2 := by
  dsimp only
  by_cases h : x % 2 = 1
  · rw [decide_eq_true h]
    change 1 + -x = (1 - x) / 2 + (1 - x) / 2
    omega
  · rw [decide_eq_false h]
    change 0 + -x = (0 - x) / 2 + (0 - x) / 2
    omega

private def resHomologyAtZero : Homology resZ2Complex 0 ≃ Bool where
  toFun := homologyTo (X := resZ2Complex) (n := 0) parity (by
    intro w
    change decide (Int.add w w % 2 = 1) = false
    have h : Int.add w w % 2 ≠ 1 := intDoubleEven w
    simp [h])
  invFun b := Quot.mk _ ⟨parityRep b, rfl⟩
  left_inv := by
    refine Quot.ind fun z => ?_
    let x : Int := z.val
    let r : Int := parityRep (decide (x % 2 = 1))
    apply Quot.sound
    refine ⟨(r - x) / 2, ?_⟩
    exact parityDifference x
  right_inv b := by cases b <;> rfl

private def concHomologyAtZero : Homology concZ2Complex 0 ≃ Bool :=
  degreeWithZeroDifferentials concZ2Complex 0 (fun _ => rfl) (fun _ => rfl)

private theorem exampleHomology (n : Int) :
    Nonempty (HomologyIso resZ2Complex concZ2Complex n) := by
  by_cases h0 : n = 0
  · subst n
    let e := resHomologyAtZero.trans concHomologyAtZero.symm
    exact ⟨⟨e, e.symm, e.left_inv, e.right_inv⟩⟩
  · letI := resHomologyOther n h0
    letI := concHomologyOther n h0
    exact ⟨⟨fun _ => homologyZero _ _, fun _ => homologyZero _ _,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩⟩

private theorem torsionResSubsingleton :
    Subsingleton (Homology (applyFunctor torsion2Functor resZ2Complex) 0) := by
  refine subsingletonHomology _ _ (fun x _ => Subtype.ext ?_)
  have hx := x.property
  change Int.add x.val x.val = (0 : Int) at hx
  exact intDoubleZero _ hx

private theorem torsionDistinguishes :
    ¬ Nonempty (HomologyIso (applyFunctor torsion2Functor resZ2Complex)
      (applyFunctor torsion2Functor concZ2Complex) 0) := by
  rintro ⟨iso⟩
  let X := applyFunctor torsion2Functor concZ2Complex
  let e := degreeWithZeroDifferentials X 0 (fun _ => rfl) (fun _ => rfl)
  let a : (X.obj 0).Carrier := ⟨false, rfl⟩
  let b : (X.obj 0).Carrier := ⟨true, rfl⟩
  letI := torsionResSubsingleton
  have h : iso.invFun (e.symm a) = iso.invFun (e.symm b) := Subsingleton.elim _ _
  have h' : e.symm a = e.symm b := (iso.right_inv _).symm.trans
    ((congrArg iso.toFun h).trans (iso.right_inv _))
  have hab : a = b := e.symm.injective h'
  exact Bool.noConfusion (congrArg Subtype.val hab)

private theorem exampleNotEquivalent : ¬ ChainHomotopyEquiv resZ2Complex concZ2Complex := by
  intro he
  exact torsionDistinguishes (homotopyHomology _ _ (functorInvariance torsion2Functor _ _ he) 0)


end OMA.S_mo_435414

open OMA.S_mo_435414 in
theorem OMA.solution : type_of% @OMA.S_mo_435414.main := by
  refine ⟨homotopyHomology, ?_,
    ⟨exampleHomology, exampleNotEquivalent, torsionDistinguishes⟩,
    ⟨nullHomotopy, contractible, intProjective, zmodTwoNotProjective⟩⟩
  intro F X Y h
  have hF := functorInvariance F X Y h
  exact ⟨hF, homotopyHomology _ _ hF⟩
