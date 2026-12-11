import OMAStatements.S_mo_177430
import Mathlib.Data.ZMod.Basic

-- Crux. For every commutative ring R, all complexes A, B, D over R, and all short exact
-- cochain maps u : A → B and v : B → D, for every degree n, every pair of
-- cocycles z₁,z₂ of D in degree n, every pair b₁,b₂ in Bⁿ, and every pair of
-- cocycles a₁,a₂ of A in degree n+1, if v(bᵢ)=zᵢ and u(aᵢ)=d(bᵢ) for both i,
-- and z₁-z₂ is a coboundary, then a₁-a₂ is a coboundary.

open OMA.S_mo_177430

universe u

namespace OMA.MO177430

variable {R : OMA.S_mo_177430.CommRing.{u}}

private abbrev groupOf (A : RModule R) : AddCommGroup A.carrier := by
  letI : Zero A.carrier := ⟨A.zero⟩
  letI : Add A.carrier := ⟨A.add⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  exact {
    add := A.add
    zero := A.zero
    neg := A.neg
    add_assoc := A.add_assoc
    zero_add := A.zero_add
    add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
    neg_add_cancel := A.neg_add_cancel
    add_comm := A.add_comm
    nsmul := nsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := zsmulRec
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

private def sub (A : RModule R) (x y : A.carrier) : A.carrier :=
  A.add x (A.neg y)

private theorem subZero (A : RModule R) (x y : A.carrier) :
    sub A x y = A.zero ↔ x = y := by
  letI := groupOf A
  change x - y = 0 ↔ x = y
  exact sub_eq_zero

private theorem subRightZero (A : RModule R) (x : A.carrier) :
    sub A x A.zero = x := by
  letI := groupOf A
  change x - 0 = x
  exact sub_zero x

private theorem subAddCancel (A : RModule R) (x y : A.carrier) :
    A.add (sub A x y) y = x := by
  letI := groupOf A
  change x - y + y = x
  exact sub_add_cancel x y

private def additive {A B : RModule R} (f : LinMap A B) :
    letI := groupOf A
    letI := groupOf B
    A.carrier →+ B.carrier := by
  letI := groupOf A
  letI := groupOf B
  exact AddMonoidHom.mk' f.toFun f.map_add

private theorem mapZero {A B : RModule R} (f : LinMap A B) : f.toFun A.zero = B.zero := by
  letI := groupOf A
  letI := groupOf B
  exact (additive f).map_zero

private theorem mapSub {A B : RModule R} (f : LinMap A B) (x y : A.carrier) :
    f.toFun (sub A x y) = sub B (f.toFun x) (f.toFun y) := by
  letI := groupOf A
  letI := groupOf B
  exact _root_.map_sub (additive f) x y

private theorem smulZero (A : RModule R) (r : R.carrier) : A.smul r A.zero = A.zero := by
  letI := groupOf A
  exact (AddMonoidHom.mk' (A.smul r) (A.smul_add r)).map_zero

private theorem sumZero (A : RModule R) (x : A.carrier) : A.add x A.zero = x :=
  (A.add_comm x A.zero).trans (A.zero_add x)

private theorem kerInj {A B : RModule R} (f : LinMap A B)
    (h : ∀ x, f.toFun x = B.zero → x = A.zero) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  intro x y hxy
  apply (subZero A x y).mp
  apply h
  rw [mapSub, hxy]
  exact (subZero B _ _).mpr rfl

private theorem quotEq {A : RModule R} (S : Submodule A) (x y : A.carrier) :
    quotMk A S x = quotMk A S y ↔ S.mem (sub A x y) := by
  letI := groupOf A
  let T : Setoid A.carrier :=
    { r := QuotRel A S
      iseqv := {
        refl := fun a => by
          change S.mem (a - a)
          rw [sub_self]
          exact S.zero_mem
        symm := by
          intro a b h
          change S.mem (a - b) at h
          change S.mem (b - a)
          have hh : S.mem (-(a - b)) := S.neg_mem h
          simpa only [neg_sub] using hh
        trans := by
          intro a b c h₁ h₂
          change S.mem (a - b) at h₁
          change S.mem (b - c) at h₂
          change S.mem (a - c)
          have hh : S.mem ((a - b) + (b - c)) := S.add_mem h₁ h₂
          simpa only [sub_add_sub_cancel] using hh } }
  constructor
  · intro h
    let f : QuotCarrier A S → Quotient T :=
      Quot.lift (Quotient.mk T) (fun _ _ h => Quotient.sound h)
    exact Quotient.exact (congrArg f h)
  · intro h
    exact Quot.sound (r := QuotRel A S) h

private theorem classEq {C : CochainComplex R} {n : Nat} (x y : Cocycle C n) :
    cohomologyClass C n x = cohomologyClass C n y ↔
      IsCoboundary C n (sub (cocycleMod C n) x y) :=
  quotEq (coboundarySub C n) x y

private theorem classZero {C : CochainComplex R} {n : Nat} (x : Cocycle C n) :
    cohomologyClass C n x = (cohomologyMod C n).zero ↔ IsCoboundary C n x := by
  have h := classEq (C := C) (n := n) x (cocycleMod C n).zero
  rw [subRightZero (cocycleMod C n) x] at h
  exact h

private def cycleMap {C D : CochainComplex R} (f : CochainMap C D) (n : Nat)
    (x : Cocycle C n) : Cocycle D n :=
  ⟨(f.f n).toFun x.1, by
    rw [f.comm, x.2, mapZero]⟩

private theorem cohomMapClass {C D : CochainComplex R} (f : CochainMap C D) (n : Nat)
    (x : Cocycle C n) :
    (cohomologyMap f n).toFun (cohomologyClass C n x) = cohomologyClass D n (cycleMap f n x) :=
  rfl

section Connecting

variable {A B D : CochainComplex R} {i : CochainMap A B} {p : CochainMap B D}

private theorem compositeZero (h : IsShortExact i p) (n : Nat) (a : (A.obj n).carrier) :
    (p.f n).toFun ((i.f n).toFun a) = (D.obj n).zero :=
  (h.exact n _).mpr ⟨a, rfl⟩

private theorem liftCycle (h : IsShortExact i p) (n : Nat) (z : Cocycle D n) :
    ∃ (b : (B.obj n).carrier) (a : Cocycle A (n + 1)),
      (p.f n).toFun b = z.1 ∧ (i.f (n + 1)).toFun a.1 = (B.d n).toFun b := by
  obtain ⟨b, hb⟩ := h.v_surj n z.1
  obtain ⟨a, ha⟩ := (h.exact (n + 1) ((B.d n).toFun b)).mp (by
    rw [← p.comm, hb, z.2])
  have hz : (A.d (n + 1)).toFun a = (A.obj (n + 2)).zero := by
    apply h.u_inj (n + 2)
    rw [← i.comm, ha, B.d_comp_d, mapZero]
  exact ⟨b, ⟨a, hz⟩, hb, ha⟩

private theorem liftsDiffer (h : IsShortExact i p) (n : Nat)
    (z₁ z₂ : Cocycle D n) (b₁ b₂ : (B.obj n).carrier) (a₁ a₂ : Cocycle A (n + 1))
    (hb₁ : (p.f n).toFun b₁ = z₁.1) (hb₂ : (p.f n).toFun b₂ = z₂.1)
    (ha₁ : (i.f (n + 1)).toFun a₁.1 = (B.d n).toFun b₁)
    (ha₂ : (i.f (n + 1)).toFun a₂.1 = (B.d n).toFun b₂)
    (hz : IsCoboundary D n (sub (cocycleMod D n) z₁ z₂)) :
    IsCoboundary A (n + 1) (sub (cocycleMod A (n + 1)) a₁ a₂) := by
  let b := sub (B.obj n) b₁ b₂
  have hp : (p.f n).toFun b = sub (D.obj n) z₁.1 z₂.1 := by
    dsimp only [b]
    rw [mapSub, hb₁, hb₂]
  have hi : (i.f (n + 1)).toFun (sub (A.obj (n + 1)) a₁.1 a₂.1) = (B.d n).toFun b := by
    dsimp only [b]
    rw [mapSub, mapSub, ha₁, ha₂]
  change ∃ a, (A.d n).toFun a = sub (A.obj (n + 1)) a₁.1 a₂.1
  have hb : ∃ w : (B.obj n).carrier, (p.f n).toFun w = (p.f n).toFun b ∧
      (B.d n).toFun w = (B.obj (n + 1)).zero := by
    cases n with
    | zero =>
      change sub (D.obj 0) z₁.1 z₂.1 = (D.obj 0).zero at hz
      exact ⟨(B.obj 0).zero, by rw [mapZero, hp, hz], mapZero _⟩
    | succ k =>
      change ∃ x, (D.d k).toFun x = sub (D.obj (k + 1)) z₁.1 z₂.1 at hz
      obtain ⟨x, hx⟩ := hz
      obtain ⟨y, hy⟩ := h.v_surj k x
      exact ⟨(B.d k).toFun y, by rw [← p.comm, hy, hx, hp], B.d_comp_d k y⟩
  obtain ⟨w, hw, hwz⟩ := hb
  obtain ⟨a, ha⟩ := (h.exact n (sub (B.obj n) b w)).mp (by
    rw [mapSub, hw]
    exact (subZero _ _ _).mpr rfl)
  refine ⟨a, h.u_inj (n + 1) _ _ ?_⟩
  rw [← i.comm, ha, mapSub, hwz, subRightZero, hi]

private noncomputable def chosenB (h : IsShortExact i p) (n : Nat) (z : Cocycle D n) :
    (B.obj n).carrier :=
  Classical.choose (liftCycle h n z)

private noncomputable def chosenA (h : IsShortExact i p) (n : Nat) (z : Cocycle D n) :
    Cocycle A (n + 1) :=
  Classical.choose (Classical.choose_spec (liftCycle h n z))

private theorem chosenSpec (h : IsShortExact i p) (n : Nat) (z : Cocycle D n) :
    (p.f n).toFun (chosenB h n z) = z.1 ∧
    (i.f (n + 1)).toFun (chosenA h n z).1 = (B.d n).toFun (chosenB h n z) :=
  Classical.choose_spec (Classical.choose_spec (liftCycle h n z))

private theorem connectingRep (h : IsShortExact i p) (n : Nat) (z : Cocycle D n)
    (b : (B.obj n).carrier) (a : Cocycle A (n + 1))
    (hb : (p.f n).toFun b = z.1) (ha : (i.f (n + 1)).toFun a.1 = (B.d n).toFun b) :
    cohomologyClass A (n + 1) (chosenA h n z) = cohomologyClass A (n + 1) a := by
  apply (classEq _ _).mpr
  exact liftsDiffer h n z z _ _ _ _ (chosenSpec h n z).1 hb (chosenSpec h n z).2 ha
    ((classEq z z).mp rfl)

private noncomputable def connecting (h : IsShortExact i p) (n : Nat) :
    LinMap (cohomologyMod D n) (cohomologyMod A (n + 1)) where
  toFun := Quot.lift (fun z => cohomologyClass A (n + 1) (chosenA h n z))
    (fun z₁ z₂ hz => (classEq _ _).mpr
      (liftsDiffer h n z₁ z₂ _ _ _ _ (chosenSpec h n z₁).1 (chosenSpec h n z₂).1
        (chosenSpec h n z₁).2 (chosenSpec h n z₂).2 hz))
  map_add x y := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    change cohomologyClass A (n + 1) (chosenA h n ((cocycleMod D n).add x y)) =
      cohomologyClass A (n + 1) ((cocycleMod A (n + 1)).add (chosenA h n x) (chosenA h n y))
    apply connectingRep h n _ ((B.obj n).add (chosenB h n x) (chosenB h n y))
    · change _ = (D.obj n).add x.1 y.1
      rw [(p.f n).map_add, (chosenSpec h n x).1, (chosenSpec h n y).1]
    · change (i.f (n + 1)).toFun ((A.obj (n + 1)).add (chosenA h n x).1 (chosenA h n y).1) = _
      rw [(i.f (n + 1)).map_add, (B.d n).map_add, (chosenSpec h n x).2, (chosenSpec h n y).2]
  map_smul r x := by
    induction x using Quot.ind with | _ x =>
    change cohomologyClass A (n + 1) (chosenA h n ((cocycleMod D n).smul r x)) =
      cohomologyClass A (n + 1) ((cocycleMod A (n + 1)).smul r (chosenA h n x))
    apply connectingRep h n _ ((B.obj n).smul r (chosenB h n x))
    · change _ = (D.obj n).smul r x.1
      rw [(p.f n).map_smul, (chosenSpec h n x).1]
    · change (i.f (n + 1)).toFun ((A.obj (n + 1)).smul r (chosenA h n x).1) = _
      rw [(i.f (n + 1)).map_smul, (B.d n).map_smul, (chosenSpec h n x).2]

private theorem isConnecting (h : IsShortExact i p) (n : Nat) :
    IsConnectingHom i p n (connecting h n) :=
  connectingRep h n

private theorem initInj (h : IsShortExact i p) :
    ∀ x y, (cohomologyMap i 0).toFun x = (cohomologyMap i 0).toFun y → x = y := by
  apply kerInj
  intro x
  induction x using Quot.ind with | _ a =>
  intro ha
  change (cohomologyMap i 0).toFun (cohomologyClass A 0 a) = _ at ha
  have hz := (classZero (cycleMap i 0 a)).mp ((cohomMapClass i 0 a).symm.trans ha)
  change (i.f 0).toFun a.1 = (B.obj 0).zero at hz
  apply (classZero a).mpr
  change a.1 = (A.obj 0).zero
  exact h.u_inj 0 _ _ (hz.trans (mapZero _).symm)

private theorem compPI (h : IsShortExact i p) (n : Nat)
    (x : (cohomologyMod A n).carrier) :
    (cohomologyMap p n).toFun ((cohomologyMap i n).toFun x) = (cohomologyMod D n).zero := by
  induction x using Quot.ind with | _ a =>
  change (cohomologyMap p n).toFun ((cohomologyMap i n).toFun (cohomologyClass A n a)) = _
  rw [cohomMapClass i n a, cohomMapClass p n (cycleMap i n a)]
  have hz : cycleMap p n (cycleMap i n a) = (cocycleMod D n).zero :=
    Subtype.ext (compositeZero h n a.1)
  exact congrArg (cohomologyClass D n) hz

private theorem compDP (h : IsShortExact i p) (n : Nat)
    (x : (cohomologyMod B n).carrier) :
    (connecting h n).toFun ((cohomologyMap p n).toFun x) = (cohomologyMod A (n + 1)).zero := by
  induction x using Quot.ind with | _ b =>
  change (connecting h n).toFun ((cohomologyMap p n).toFun (cohomologyClass B n b)) = _
  rw [cohomMapClass p n b]
  apply isConnecting h n (cycleMap p n b) b.1 (cocycleMod A (n + 1)).zero rfl
  change (i.f (n + 1)).toFun (A.obj (n + 1)).zero = (B.d n).toFun b.1
  rw [mapZero, b.2]

private theorem compID (h : IsShortExact i p) (n : Nat)
    (x : (cohomologyMod D n).carrier) :
    (cohomologyMap i (n + 1)).toFun ((connecting h n).toFun x) = (cohomologyMod B (n + 1)).zero := by
  induction x using Quot.ind with | _ z =>
  change (cohomologyMap i (n + 1)).toFun (cohomologyClass A (n + 1) (chosenA h n z)) = _
  rw [cohomMapClass]
  exact (classZero _).mpr ⟨chosenB h n z, (chosenSpec h n z).2.symm⟩

private theorem liftBoundary (h : IsShortExact i p) (n : Nat) (z : Cocycle D n)
    (hz : IsCoboundary D n z) :
    ∃ w : Cocycle B n, IsCoboundary B n w ∧ (p.f n).toFun w.1 = z.1 := by
  cases n with
  | zero =>
    exact ⟨(cocycleMod B 0).zero, rfl, (mapZero (p.f 0)).trans hz.symm⟩
  | succ n =>
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := h.v_surj n a
    refine ⟨⟨(B.d n).toFun b, B.d_comp_d n b⟩, ⟨b, rfl⟩, ?_⟩
    rw [← p.comm, hb, ha]

private theorem exactAtB (h : IsShortExact i p) (n : Nat) (x : (cohomologyMod B n).carrier) :
    (cohomologyMap p n).toFun x = (cohomologyMod D n).zero ↔
      ∃ y, (cohomologyMap i n).toFun y = x := by
  constructor
  · induction x using Quot.ind with | _ z =>
    intro hz
    change (cohomologyMap p n).toFun (cohomologyClass B n z) = _ at hz
    rw [cohomMapClass p n z] at hz
    obtain ⟨w, hw, hpw⟩ := liftBoundary h n (cycleMap p n z) ((classZero _).mp hz)
    let b := sub (cocycleMod B n) z w
    have hb : (p.f n).toFun b.1 = (D.obj n).zero := by
      change (p.f n).toFun (sub (B.obj n) z.1 w.1) = _
      rw [mapSub, hpw]
      exact (subZero _ _ _).mpr rfl
    obtain ⟨a, ha⟩ := (h.exact n b.1).mp hb
    have hza : (A.d n).toFun a = (A.obj (n + 1)).zero := by
      apply h.u_inj (n + 1)
      rw [← i.comm, ha, b.2, mapZero]
    refine ⟨cohomologyClass A n ⟨a, hza⟩, ?_⟩
    have hab : cycleMap i n ⟨a, hza⟩ = b := Subtype.ext ha
    change (cohomologyMap i n).toFun (cohomologyClass A n ⟨a, hza⟩) = cohomologyClass B n z
    rw [cohomMapClass i n ⟨a, hza⟩, hab]
    have he := subAddCancel (cocycleMod B n) z w
    have hc : (cohomologyMod B n).add (cohomologyClass B n b) (cohomologyClass B n w) =
        cohomologyClass B n z := congrArg (cohomologyClass B n) he
    rw [(classZero w).mpr hw, sumZero] at hc
    exact hc
  · rintro ⟨y, rfl⟩
    exact compPI h n y

private theorem exactAtD (h : IsShortExact i p) (n : Nat) (x : (cohomologyMod D n).carrier) :
    (connecting h n).toFun x = (cohomologyMod A (n + 1)).zero ↔
      ∃ y, (cohomologyMap p n).toFun y = x := by
  constructor
  · induction x using Quot.ind with | _ z =>
    intro hz
    obtain ⟨b, a, hb, ha⟩ := liftCycle h n z
    change (connecting h n).toFun (cohomologyClass D n z) = _ at hz
    rw [isConnecting h n z b a hb ha] at hz
    obtain ⟨w, hw⟩ := (classZero a).mp hz
    have hw' : (A.d n).toFun w = a.1 := hw
    let b' : Cocycle B n :=
      ⟨sub (B.obj n) b ((i.f n).toFun w), by
        rw [mapSub, i.comm, hw', ha]
        exact (subZero _ _ _).mpr rfl⟩
    refine ⟨cohomologyClass B n b', ?_⟩
    change (cohomologyMap p n).toFun (cohomologyClass B n b') = cohomologyClass D n z
    rw [cohomMapClass]
    apply congrArg (cohomologyClass D n)
    apply Subtype.ext
    change (p.f n).toFun (sub (B.obj n) b ((i.f n).toFun w)) = z.1
    rw [mapSub, compositeZero h, subRightZero, hb]
  · rintro ⟨y, rfl⟩
    exact compDP h n y

private theorem exactAtA (h : IsShortExact i p) (n : Nat)
    (x : (cohomologyMod A (n + 1)).carrier) :
    (cohomologyMap i (n + 1)).toFun x = (cohomologyMod B (n + 1)).zero ↔
      ∃ y, (connecting h n).toFun y = x := by
  constructor
  · induction x using Quot.ind with | _ a =>
    intro ha
    change (cohomologyMap i (n + 1)).toFun (cohomologyClass A (n + 1) a) = _ at ha
    rw [cohomMapClass i (n + 1) a] at ha
    obtain ⟨b, hb⟩ := (classZero _).mp ha
    have hb' : (B.d n).toFun b = (i.f (n + 1)).toFun a.1 := hb
    let z : Cocycle D n := ⟨(p.f n).toFun b, by rw [p.comm, hb', compositeZero h]⟩
    exact ⟨cohomologyClass D n z, isConnecting h n z b a rfl hb'.symm⟩
  · rintro ⟨y, rfl⟩
    exact compID h n y

private theorem longComp (h : IsShortExact i p) (n m : Nat)
    (x : (longSeqObjAux A B D n m).carrier) :
    (longSeqDiffAux i p (connecting h) n (m + 1)).toFun
        ((longSeqDiffAux i p (connecting h) n m).toFun x) =
      (longSeqObjAux A B D n (m + 2)).zero := by
  match m with
  | 0 => exact compPI h n x
  | 1 => exact compDP h n x
  | 2 => exact compID h n x
  | m + 3 => exact longComp h (n + 1) m x
termination_by m

private theorem longExactAt (h : IsShortExact i p) (n m : Nat)
    (y : (longSeqObjAux A B D n (m + 1)).carrier) :
    (longSeqDiffAux i p (connecting h) n (m + 1)).toFun y =
        (longSeqObjAux A B D n (m + 2)).zero ↔
      ∃ x, (longSeqDiffAux i p (connecting h) n m).toFun x = y := by
  match m with
  | 0 => exact exactAtB h n y
  | 1 => exact exactAtD h n y
  | 2 => exact exactAtA h n y
  | m + 3 => exact longExactAt h (n + 1) m y
termination_by m

private noncomputable def longComplex (h : IsShortExact i p) : CochainComplex R :=
  ⟨longSeqObjAux A B D 0, longSeqDiffAux i p (connecting h) 0, longComp h 0⟩

private theorem longExact (h : IsShortExact i p) : IsExactComplex (longComplex h) :=
  ⟨initInj h, longExactAt h 0⟩

end Connecting

section Tensor

variable {A N P : RModule R}

private theorem pureLeftAdd (a b : A.carrier) (x : N.carrier) :
    tmul (A.add a b) x = (tensorMod A N).add (tmul a x) (tmul b x) :=
  Quot.sound (TensorRel.add_left a b x)

private theorem pureRightAdd (a : A.carrier) (x y : N.carrier) :
    tmul a (N.add x y) = (tensorMod A N).add (tmul a x) (tmul a y) :=
  Quot.sound (TensorRel.add_right a x y)

private theorem pureBalance (r : R.carrier) (a : A.carrier) (x : N.carrier) :
    tmul (A.smul r a) x = tmul a (N.smul r x) :=
  Quot.sound (TensorRel.smul_mid r a x)

private def pureLeft (A : RModule R) {N : RModule R} (x : N.carrier) :
    LinMap A (tensorMod A N) where
  toFun a := tmul a x
  map_add a b := pureLeftAdd a b x
  map_smul _ _ := rfl

private def pureRight {A : RModule R} (N : RModule R) (a : A.carrier) :
    LinMap N (tensorMod A N) where
  toFun x := tmul a x
  map_add x y := pureRightAdd a x y
  map_smul r x := (pureBalance r a x).symm

private def compose {A B D : RModule R} (g : LinMap B D) (f : LinMap A B) : LinMap A D where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

private def zeroMap (A B : RModule R) : LinMap A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add _).symm
  map_smul r _ := (smulZero B r).symm

private def idMap (A : RModule R) : LinMap A A where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

private theorem tensorHomExt (f g : LinMap (tensorMod A N) P)
    (h : ∀ a x, f.toFun (tmul a x) = g.toFun (tmul a x))
    (q : (tensorMod A N).carrier) : f.toFun q = g.toFun q := by
  induction q using Quot.ind with | _ l =>
  induction l with
  | nil => exact (mapZero f).trans (mapZero g).symm
  | cons a l ih =>
    change f.toFun ((tensorMod A N).add (tmul a.1 a.2) (Quot.mk (TensorRel A N) l)) =
      g.toFun ((tensorMod A N).add (tmul a.1 a.2) (Quot.mk (TensorRel A N) l))
    rw [f.map_add (tmul a.1 a.2) (Quot.mk (TensorRel A N) l),
      g.map_add (tmul a.1 a.2) (Quot.mk (TensorRel A N) l), h a.1 a.2, ih]

private structure Balanced (A N P : RModule R) where
  eval : A.carrier → N.carrier → P.carrier
  addLeft : ∀ a b x, eval (A.add a b) x = P.add (eval a x) (eval b x)
  addRight : ∀ a x y, eval a (N.add x y) = P.add (eval a x) (eval a y)
  scaleLeft : ∀ r a x, eval (A.smul r a) x = P.smul r (eval a x)
  balance : ∀ r a x, eval (A.smul r a) x = eval a (N.smul r x)

private def tensorSum (f : Balanced A N P) : List (A.carrier × N.carrier) → P.carrier
  | [] => P.zero
  | a :: l => P.add (f.eval a.1 a.2) (tensorSum f l)

private theorem tensorSumAppend (f : Balanced A N P) (l k : List (A.carrier × N.carrier)) :
    tensorSum f (l ++ k) = P.add (tensorSum f l) (tensorSum f k) := by
  induction l with
  | nil => exact (P.zero_add _).symm
  | cons a l ih =>
    change P.add (f.eval a.1 a.2) (tensorSum f (l ++ k)) =
      P.add (P.add (f.eval a.1 a.2) (tensorSum f l)) (tensorSum f k)
    rw [ih, P.add_assoc]

private theorem tensorSumRespect (f : Balanced A N P)
    {l k : List (A.carrier × N.carrier)} (h : TensorRel A N l k) :
    tensorSum f l = tensorSum f k := by
  induction h with
  | add_comm l k => rw [tensorSumAppend, tensorSumAppend, P.add_comm]
  | zero_left x =>
    let g : LinMap A P := ⟨fun a => f.eval a x, fun a b => f.addLeft a b x,
      fun r a => f.scaleLeft r a x⟩
    change P.add (g.toFun A.zero) P.zero = P.zero
    rw [mapZero, P.zero_add]
  | add_left a b x => simp only [tensorSum, f.addLeft, sumZero]
  | add_right a x y => simp only [tensorSum, f.addRight, sumZero]
  | smul_mid r a x => simp only [tensorSum, f.balance r a x]
  | append_left l _ ih => rw [tensorSumAppend, tensorSumAppend, ih]
  | append_right l _ ih => rw [tensorSumAppend, tensorSumAppend, ih]

private def tensorDesc (f : Balanced A N P) : LinMap (tensorMod A N) P where
  toFun := Quot.lift (tensorSum f) (fun _ _ h => tensorSumRespect f h)
  map_add x y := by
    induction x using Quot.ind with | _ l =>
    induction y using Quot.ind with | _ k =>
    exact tensorSumAppend f l k
  map_smul r x := by
    induction x using Quot.ind with | _ l =>
    induction l with
    | nil => exact (smulZero P r).symm
    | cons a l ih =>
      change P.add (f.eval (A.smul r a.1) a.2)
          (tensorSum f (l.map fun t => (A.smul r t.1, t.2))) =
        P.smul r (P.add (f.eval a.1 a.2) (tensorSum f l))
      change tensorSum f (l.map fun t => (A.smul r t.1, t.2)) = P.smul r (tensorSum f l) at ih
      rw [f.scaleLeft, ih, P.smul_add]

private theorem tensorDescPure (f : Balanced A N P) (a : A.carrier) (x : N.carrier) :
    (tensorDesc f).toFun (tmul a x) = f.eval a x :=
  sumZero P _

end Tensor

section BaseChange

variable (C : CochainComplex R) (M : RModule R) (n : Nat)

private def changeEval : (cohomologyMod C n).carrier → M.carrier →
    (cohomologyMod (tensorComplex C M) n).carrier :=
  Quot.lift (fun z m => cohomologyClass (tensorComplex C M) n (cocycleTensor C M n z m))
    (fun z w h => by
      funext m
      apply (classEq _ _).mpr
      have hs : IsCoboundary C n (sub (cocycleMod C n) z w) := h
      have ht : tmul (sub (C.obj n) z.1 w.1) m =
          sub (tensorMod (C.obj n) M) (tmul z.1 m) (tmul w.1 m) :=
        mapSub (pureLeft (C.obj n) m) z.1 w.1
      cases n with
      | zero =>
        change sub (tensorMod (C.obj 0) M) (tmul z.1 m) (tmul w.1 m) =
          (tensorMod (C.obj 0) M).zero
        change sub (C.obj 0) z.1 w.1 = (C.obj 0).zero at hs
        rw [← ht, hs]
        exact mapZero (pureLeft (C.obj 0) m)
      | succ k =>
        obtain ⟨b, hb⟩ := hs
        refine ⟨tmul b m, ?_⟩
        change tmul ((C.d k).toFun b) m =
          sub (tensorMod (C.obj (k + 1)) M) (tmul z.1 m) (tmul w.1 m)
        change (C.d k).toFun b = sub (C.obj (k + 1)) z.1 w.1 at hb
        rw [hb, ht])

private def changeBalanced : Balanced (cohomologyMod C n) M
    (cohomologyMod (tensorComplex C M) n) where
  eval := changeEval C M n
  addLeft a b x := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    apply congrArg (cohomologyClass (tensorComplex C M) n)
    exact Subtype.ext (pureLeftAdd a.1 b.1 x)
  addRight a x y := by
    induction a using Quot.ind with | _ a =>
    apply congrArg (cohomologyClass (tensorComplex C M) n)
    exact Subtype.ext (pureRightAdd a.1 x y)
  scaleLeft r a x := by
    induction a using Quot.ind with | _ a =>
    rfl
  balance r a x := by
    induction a using Quot.ind with | _ a =>
    apply congrArg (cohomologyClass (tensorComplex C M) n)
    exact Subtype.ext (pureBalance r a.1 x)

private def baseChange : LinMap (tensorMod (cohomologyMod C n) M)
    (cohomologyMod (tensorComplex C M) n) :=
  tensorDesc (changeBalanced C M n)

private theorem baseChangePure : IsBaseChangeMap C M n (baseChange C M n) :=
  fun z m => tensorDescPure (changeBalanced C M n) (cohomologyClass C n z) m

end BaseChange

section Comparison

variable {A B D : CochainComplex R} {i : CochainMap A B} {p : CochainMap B D}

private theorem baseNatural (f : CochainMap A B) (M : RModule R) (n : Nat)
    (q : (tensorMod (cohomologyMod A n) M).carrier) :
    (cohomologyMap (tensorCochainMap f M) n).toFun ((baseChange A M n).toFun q) =
      (baseChange B M n).toFun ((tensorMapLeft (cohomologyMap f n) M).toFun q) := by
  apply tensorHomExt (compose (cohomologyMap (tensorCochainMap f M) n) (baseChange A M n))
    (compose (baseChange B M n) (tensorMapLeft (cohomologyMap f n) M)) _ q
  intro a x
  induction a using Quot.ind with | _ z =>
  change (cohomologyMap (tensorCochainMap f M) n).toFun
      ((baseChange A M n).toFun (tmul (cohomologyClass A n z) x)) =
    (baseChange B M n).toFun (tmul ((cohomologyMap f n).toFun (cohomologyClass A n z)) x)
  rw [baseChangePure A M n z x, cohomMapClass (tensorCochainMap f M) n (cocycleTensor A M n z x),
    cohomMapClass f n z, baseChangePure B M n (cycleMap f n z) x]
  rfl

private theorem baseConnecting (h : IsShortExact i p) (M : RModule R)
    (hM : IsShortExact (tensorCochainMap i M) (tensorCochainMap p M)) (n : Nat)
    (q : (tensorMod (cohomologyMod D n) M).carrier) :
    (connecting hM n).toFun ((baseChange D M n).toFun q) =
      (baseChange A M (n + 1)).toFun ((tensorMapLeft (connecting h n) M).toFun q) := by
  apply tensorHomExt (compose (connecting hM n) (baseChange D M n))
    (compose (baseChange A M (n + 1)) (tensorMapLeft (connecting h n) M)) _ q
  intro a x
  induction a using Quot.ind with | _ z =>
  obtain ⟨b, a, hb, ha⟩ := liftCycle h n z
  change (connecting hM n).toFun ((baseChange D M n).toFun (tmul (cohomologyClass D n z) x)) =
    (baseChange A M (n + 1)).toFun (tmul ((connecting h n).toFun (cohomologyClass D n z)) x)
  rw [baseChangePure D M n z x, isConnecting h n z b a hb ha, baseChangePure A M (n + 1) a x]
  apply isConnecting hM n (cocycleTensor D M n z x) (tmul b x) (cocycleTensor A M (n + 1) a x)
  · exact congrArg (fun t => tmul (M := D.obj n) (N := M) t x) hb
  · exact congrArg (fun t => tmul (M := B.obj (n + 1)) (N := M) t x) ha

private def baseSequence (M : RModule R) :
    (n m : Nat) → LinMap (tensorMod (longSeqObjAux A B D n m) M)
      (longSeqObjAux (tensorComplex A M) (tensorComplex B M) (tensorComplex D M) n m)
  | n, 0 => baseChange A M n
  | n, 1 => baseChange B M n
  | n, 2 => baseChange D M n
  | n, m + 3 => baseSequence M (n + 1) m

private theorem baseSeqPure (M : RModule R) (n m : Nat) :
    IsBaseChangeSeqAux M n m (baseSequence (A := A) (B := B) (D := D) M n m) := by
  match m with
  | 0 => exact baseChangePure A M n
  | 1 => exact baseChangePure B M n
  | 2 => exact baseChangePure D M n
  | m + 3 => exact baseSeqPure M (n + 1) m
termination_by m

private theorem baseSeqComm (h : IsShortExact i p) (M : RModule R)
    (hM : IsShortExact (tensorCochainMap i M) (tensorCochainMap p M))
    (n m : Nat) (x : (tensorMod (longSeqObjAux A B D n m) M).carrier) :
    (longSeqDiffAux (tensorCochainMap i M) (tensorCochainMap p M) (connecting hM) n m).toFun
      ((baseSequence M n m).toFun x) =
    (baseSequence M n (m + 1)).toFun ((tensorMapLeft (longSeqDiffAux i p (connecting h) n m) M).toFun x) := by
  match m with
  | 0 => exact baseNatural i M n x
  | 1 => exact baseNatural p M n x
  | 2 => exact baseConnecting h M hM n x
  | m + 3 => exact baseSeqComm h M hM (n + 1) m x
termination_by m

private noncomputable def comparison (h : IsShortExact i p) (M : RModule R)
    (hM : IsShortExact (tensorCochainMap i M) (tensorCochainMap p M)) :
    CochainMap (tensorComplex (longComplex h) M) (longComplex hM) where
  f := baseSequence M 0
  comm := baseSeqComm h M hM 0

end Comparison

section Example

private def integers : OMA.S_mo_177430.CommRing.{u} where
  carrier := ULift.{u} ℤ
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.down + b.down⟩
  neg a := ⟨-a.down⟩
  mul a b := ⟨a.down * b.down⟩
  add_assoc a b c := congrArg ULift.up (add_assoc a.down b.down c.down)
  zero_add a := congrArg ULift.up (zero_add a.down)
  add_comm a b := congrArg ULift.up (add_comm a.down b.down)
  neg_add_cancel a := congrArg ULift.up (neg_add_cancel a.down)
  mul_assoc a b c := congrArg ULift.up (mul_assoc a.down b.down c.down)
  one_mul a := congrArg ULift.up (one_mul a.down)
  mul_comm a b := congrArg ULift.up (mul_comm a.down b.down)
  left_distrib a b c := congrArg ULift.up (mul_add a.down b.down c.down)

private def regular : RModule integers.{u} where
  carrier := integers.carrier
  zero := integers.zero
  add := integers.add
  neg := integers.neg
  smul := integers.mul
  add_assoc := integers.add_assoc
  zero_add := integers.zero_add
  add_comm := integers.add_comm
  neg_add_cancel := integers.neg_add_cancel
  one_smul := integers.one_mul
  mul_smul := integers.mul_assoc
  smul_add := integers.left_distrib
  add_smul a b x := congrArg ULift.up (add_mul a.down b.down x.down)

private def modTwo : RModule integers.{u} where
  carrier := ULift.{u} (ZMod 2)
  zero := ⟨0⟩
  add a b := ⟨a.down + b.down⟩
  neg a := ⟨-a.down⟩
  smul r a := ⟨(r.down : ZMod 2) * a.down⟩
  add_assoc a b c := congrArg ULift.up (add_assoc a.down b.down c.down)
  zero_add a := congrArg ULift.up (zero_add a.down)
  add_comm a b := congrArg ULift.up (add_comm a.down b.down)
  neg_add_cancel a := congrArg ULift.up (neg_add_cancel a.down)
  one_smul a := congrArg ULift.up (by change (1 : ZMod 2) * a.down = a.down; simp)
  mul_smul r s a := congrArg ULift.up (by
    change (↑(r.down * s.down) : ZMod 2) * a.down = ↑r.down * (↑s.down * a.down)
    rw [Int.cast_mul, mul_assoc])
  smul_add r a b := congrArg ULift.up (mul_add (r.down : ZMod 2) a.down b.down)
  add_smul r s a := congrArg ULift.up (by
    change (↑(r.down + s.down) : ZMod 2) * a.down = ↑r.down * a.down + ↑s.down * a.down
    rw [Int.cast_add, add_mul])

private def trivialModule (R : OMA.S_mo_177430.CommRing.{u}) : RModule R where
  carrier := PUnit.{u + 1}
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  smul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

private def twice : LinMap regular.{u} regular.{u} where
  toFun a := ⟨2 * a.down⟩
  map_add a b := congrArg ULift.up (mul_add 2 a.down b.down)
  map_smul r a := congrArg ULift.up (by
    change 2 * (r.down * a.down) = r.down * (2 * a.down)
    rw [← mul_assoc, mul_comm (2 : ℤ) r.down, mul_assoc])

private def exampleAObj : Nat → RModule integers.{u}
  | 0 => trivialModule integers
  | _ + 1 => regular

private def exampleDObj : Nat → RModule integers.{u}
  | 0 => regular
  | _ + 1 => trivialModule integers

private def exampleA : CochainComplex integers.{u} where
  obj := exampleAObj
  d n := zeroMap (exampleAObj n) (exampleAObj (n + 1))
  d_comp_d _ _ := rfl

private def exampleB : CochainComplex integers.{u} where
  obj _ := regular
  d
    | 0 => twice
    | _ + 1 => zeroMap regular regular
  d_comp_d _ _ := rfl

private def exampleD : CochainComplex integers.{u} where
  obj := exampleDObj
  d n := zeroMap (exampleDObj n) (exampleDObj (n + 1))
  d_comp_d _ _ := rfl

private def exampleI : CochainMap exampleA.{u} exampleB.{u} where
  f
    | 0 => zeroMap (trivialModule integers) regular
    | _ + 1 => idMap regular
  comm n x := by
    cases n with
    | zero => exact mapZero twice
    | succ n => rfl

private def exampleP : CochainMap exampleB.{u} exampleD.{u} where
  f
    | 0 => idMap regular
    | _ + 1 => zeroMap regular (trivialModule integers)
  comm n x := by cases n <;> rfl

private theorem exampleSES : IsShortExact exampleI.{u} exampleP.{u} where
  u_inj n x y h := by
    cases n with
    | zero => rfl
    | succ n => exact h
  v_surj n z := by
    cases n with
    | zero => exact ⟨z, rfl⟩
    | succ n => exact ⟨regular.zero, rfl⟩
  exact n y := by
    cases n with
    | zero =>
      change y = regular.zero ↔ ∃ _ : (trivialModule integers).carrier, regular.zero = y
      exact ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    | succ n =>
      exact ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

private theorem tensorTrivial {A N : RModule R} (h : ∀ a : A.carrier, a = A.zero)
    (q : (tensorMod A N).carrier) : q = (tensorMod A N).zero := by
  apply tensorHomExt (idMap (tensorMod A N)) (zeroMap (tensorMod A N) (tensorMod A N)) _ q
  intro a x
  exact (congrArg (fun b => tmul (M := A) (N := N) b x) (h a)).trans (mapZero (pureLeft A x))

private theorem tensorZero {A B N : RModule R} (q : (tensorMod A N).carrier) :
    (tensorMapLeft (zeroMap A B) N).toFun q = (tensorMod B N).zero := by
  apply tensorHomExt (tensorMapLeft (zeroMap A B) N) (zeroMap (tensorMod A N) (tensorMod B N)) _ q
  intro a x
  exact mapZero (pureLeft B x)

private theorem tensorId {A N : RModule R} (q : (tensorMod A N).carrier) :
    (tensorMapLeft (idMap A) N).toFun q = q :=
  tensorHomExt (tensorMapLeft (idMap A) N) (idMap (tensorMod A N)) (fun _ _ => rfl) q

private theorem exampleTensorSES :
    IsShortExact (tensorCochainMap exampleI.{u} modTwo) (tensorCochainMap exampleP modTwo) where
  u_inj n x y h := by
    cases n with
    | zero =>
      exact (tensorTrivial (A := trivialModule integers) (N := modTwo) (fun _ => rfl) x).trans
        (tensorTrivial (A := trivialModule integers) (N := modTwo) (fun _ => rfl) y).symm
    | succ n =>
      exact (tensorId (A := regular) (N := modTwo) x).symm.trans
        (h.trans (tensorId (A := regular) (N := modTwo) y))
  v_surj n z := by
    cases n with
    | zero => exact ⟨z, tensorId (A := regular) (N := modTwo) z⟩
    | succ n =>
      exact ⟨(tensorMod regular modTwo).zero,
        (tensorZero (A := regular) (B := trivialModule integers) (N := modTwo) _).trans
          (tensorTrivial (A := trivialModule integers) (N := modTwo) (fun _ => rfl) z).symm⟩
  exact n y := by
    cases n with
    | zero =>
      have hp := tensorId (A := regular) (N := modTwo) y
      change (tensorMapLeft (idMap regular) modTwo).toFun y = (tensorMod regular modTwo).zero ↔
        ∃ x, (tensorMapLeft (zeroMap (trivialModule integers) regular) modTwo).toFun x = y
      constructor
      · intro h
        refine ⟨(tensorMod (trivialModule integers) modTwo).zero, ?_⟩
        exact (tensorZero _).trans (hp.symm.trans h).symm
      · rintro ⟨x, hx⟩
        exact hp.trans (hx.symm.trans (tensorZero x))
    | succ n =>
      exact ⟨fun _ => ⟨y, tensorId (A := regular) (N := modTwo) y⟩, fun _ =>
        tensorZero (A := regular) (B := trivialModule integers) (N := modTwo) y⟩

private def unitD : Cocycle exampleD.{u} 0 :=
  ⟨integers.one, rfl⟩

private def unitA : Cocycle exampleA.{u} 1 :=
  ⟨integers.one, rfl⟩

private def twoA : Cocycle exampleA.{u} 1 :=
  ⟨⟨2⟩, rfl⟩

private def odd : modTwo.{u}.carrier := ⟨1⟩

private def evaluateD : LinMap (cohomologyMod exampleD.{u} 0) regular where
  toFun := Quot.lift (fun z : Cocycle exampleD 0 => z.1)
    (fun z w h => (subZero regular z.1 w.1).mp h)
  map_add x y := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    rfl
  map_smul r x := by
    induction x using Quot.ind with | _ x =>
    rfl

private def detectOdd : Balanced (cohomologyMod exampleD.{u} 0) modTwo modTwo where
  eval a x := modTwo.smul (evaluateD.toFun a) x
  addLeft a b x := by
    rw [evaluateD.map_add]
    exact modTwo.add_smul (evaluateD.toFun a) (evaluateD.toFun b) x
  addRight a x y := modTwo.smul_add (evaluateD.toFun a) x y
  scaleLeft r a x := by
    rw [evaluateD.map_smul]
    exact modTwo.mul_smul r (evaluateD.toFun a) x
  balance r a x := by
    rw [evaluateD.map_smul]
    change modTwo.smul (integers.mul r (evaluateD.toFun a)) x =
      modTwo.smul (evaluateD.toFun a) (modTwo.smul r x)
    rw [integers.mul_comm r (evaluateD.toFun a)]
    exact modTwo.mul_smul (evaluateD.toFun a) r x

private theorem oddTensorNeZero :
    tmul (N := modTwo.{u}) (cohomologyClass exampleD 0 unitD) odd ≠
      (tensorMod (cohomologyMod exampleD 0) modTwo).zero := by
  intro h
  have he := congrArg (tensorDesc detectOdd).toFun h
  rw [tensorDescPure detectOdd (cohomologyClass exampleD 0 unitD) odd, mapZero] at he
  have ho : odd.{u} = modTwo.zero := he
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrArg ULift.down ho)

private theorem zeroH0B (x : (cohomologyMod exampleB.{u} 0).carrier) :
    x = (cohomologyMod exampleB 0).zero := by
  induction x using Quot.ind with | _ b =>
  change cohomologyClass exampleB 0 b = _
  apply (classZero (C := exampleB) (n := 0) b).mpr
  have hb : (exampleB.d 0).toFun b.1 = regular.zero := b.2
  have hz : (2 : ℤ) * b.1.down = 0 := congrArg ULift.down hb
  have hx := (mul_eq_zero.mp hz).resolve_left (by decide)
  exact congrArg ULift.up hx

private theorem exampleFailure
    (δ : (n : Nat) → LinMap (cohomologyMod exampleD.{u} n) (cohomologyMod exampleA (n + 1)))
    (hcomp : ∀ m x, (longSeqDiffAux exampleI exampleP δ 0 (m + 1)).toFun
      ((longSeqDiffAux exampleI exampleP δ 0 m).toFun x) =
        (longSeqObjAux exampleA exampleB exampleD 0 (m + 2)).zero)
    (hδ : ∀ n, IsConnectingHom exampleI exampleP n (δ n)) :
    ¬ IsExactComplex (tensorComplex
      ⟨longSeqObjAux exampleA exampleB exampleD 0, longSeqDiffAux exampleI exampleP δ 0, hcomp⟩
      modTwo) := by
  intro he
  let q : (tensorMod (cohomologyMod exampleD 0) modTwo).carrier :=
    tmul (cohomologyClass exampleD 0 unitD) odd
  have hd : (δ 0).toFun (cohomologyClass exampleD 0 unitD) = cohomologyClass exampleA 1 twoA :=
    hδ 0 unitD integers.one twoA rfl rfl
  have hs : (cohomologyMod exampleA 1).smul (ULift.up (2 : ℤ)) (cohomologyClass exampleA 1 unitA) =
      cohomologyClass exampleA 1 twoA := rfl
  have hm : modTwo.smul (ULift.up (2 : ℤ)) odd = modTwo.zero := by
    apply congrArg ULift.up
    change ((2 : ℤ) : ZMod 2) * 1 = 0
    decide
  have hq : (tensorMapLeft (δ 0) modTwo).toFun q = (tensorMod (cohomologyMod exampleA 1) modTwo).zero := by
    change tmul ((δ 0).toFun (cohomologyClass exampleD 0 unitD)) odd = _
    rw [hd, ← hs, pureBalance (ULift.up (2 : ℤ)) (cohomologyClass exampleA 1 unitA) odd, hm]
    exact mapZero (pureRight modTwo (cohomologyClass exampleA 1 unitA))
  obtain ⟨x, hx⟩ := (he.2 1 q).mp hq
  change (tensorMapLeft (cohomologyMap exampleP 0) modTwo).toFun x = q at hx
  have hx0 := tensorTrivial (N := modTwo) zeroH0B x
  exact oddTensorNeZero (hx.symm.trans ((congrArg _ hx0).trans (mapZero _)))

end Example

end OMA.MO177430

open OMA.MO177430

theorem OMA.solution : type_of% @OMA.S_mo_177430.main := by
  constructor
  · intro R M A B D i p h hM
    exact ⟨connecting h, connecting hM, longComp h 0, longComp hM 0,
      isConnecting h, isConnecting hM, longExact h, longExact hM,
      comparison h M hM, baseSeqPure M 0⟩
  · exact ⟨integers, modTwo, exampleA, exampleB, exampleD, exampleI, exampleP,
      exampleSES, exampleTensorSES, exampleFailure⟩
