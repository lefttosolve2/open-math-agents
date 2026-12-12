import OMAStatements.S_mo_479362
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open OMA.S_mo_479362
namespace OMA.P_mo_479362

instance homGroup (C : DGCat) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) := by
  letI : Add (C.Hom X Y) := ⟨C.add⟩
  letI : Neg (C.Hom X Y) := ⟨C.neg⟩
  letI : Zero (C.Hom X Y) := ⟨C.zero⟩
  exact { AddGroup.ofLeftAxioms C.add_assoc C.zero_add
      (fun a => (C.add_comm _ _).trans (C.add_neg_cancel a)) with add_comm := C.add_comm }

theorem add_form {C : DGCat} {X Y : C.Obj} (a b : C.Hom X Y) : a + b = C.add a b := rfl
theorem neg_form {C : DGCat} {X Y : C.Obj} (a : C.Hom X Y) : -a = C.neg a := rfl
theorem zero_form {C : DGCat} {X Y : C.Obj} : (0 : C.Hom X Y) = C.zero := rfl

def diff (C : DGCat) (X Y : C.Obj) : C.Hom X Y →+ C.Hom X Y :=
  AddMonoidHom.mk' C.d C.d_add
def leftMul (C : DGCat) {X Y Z : C.Obj} (g : C.Hom X Y) : C.Hom Y Z →+ C.Hom X Z :=
  AddMonoidHom.mk' (fun f => C.comp f g) (fun _ _ => C.comp_add_left _ _ _)
def rightMul (C : DGCat) {X Y Z : C.Obj} (f : C.Hom Y Z) : C.Hom X Y →+ C.Hom X Z :=
  AddMonoidHom.mk' (C.comp f) (C.comp_add_right f)

theorem dz (C : DGCat) (X Y : C.Obj) : C.d (C.zero : C.Hom X Y) = C.zero := map_zero (diff C X Y)
theorem dn (C : DGCat) {X Y : C.Obj} (a : C.Hom X Y) : C.d (C.neg a) = C.neg (C.d a) :=
  map_neg (diff C X Y) a
theorem clz (C : DGCat) {X Y Z : C.Obj} (g : C.Hom X Y) :
    C.comp (C.zero : C.Hom Y Z) g = C.zero := map_zero (leftMul C g)
theorem crz (C : DGCat) {X Y Z : C.Obj} (f : C.Hom Y Z) :
    C.comp f (C.zero : C.Hom X Y) = C.zero := map_zero (rightMul C f)
theorem cln (C : DGCat) {X Y Z : C.Obj} (f : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp (C.neg f) g = C.neg (C.comp f g) := map_neg (leftMul C g) f
theorem crn (C : DGCat) {X Y Z : C.Obj} (f : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp f (C.neg g) = C.neg (C.comp f g) := map_neg (rightMul C f) g

theorem signDeg {C : DGCat} {X Y : C.Obj} {n : Int} {a : C.Hom X Y}
    (h : C.isDeg n a) (p : Int) : C.isDeg n (koszulSign C.neg p a) := by
  unfold koszulSign
  split <;> first | exact h | exact C.isDeg_neg h

theorem subDeg {C : DGCat} {X Y : C.Obj} {n : Int} {a b : C.Hom X Y}
    (ha : C.isDeg n a) (hb : C.isDeg n b) : C.isDeg n (C.sub a b) :=
  C.isDeg_add ha (C.isDeg_neg hb)

theorem bracket {C : DGCat} {W X Y Z : C.Obj} {p q r : Int}
    {f : C.Hom Y Z} {g : C.Hom X Y} {h : C.Hom W X}
    {a : C.Hom X Z} {b : C.Hom W Y}
    (hf : IsCocycle C p f) (hh : IsCocycle C r h)
    (ha : C.isDeg (p + q - 1) a) (da : C.d a = C.comp f g)
    (hb : C.isDeg (q + r - 1) b) (db : C.d b = C.comp g h) :
    InTodaBracket C p q r f g h (todaRep C p f a b h) := by
  have deg : C.isDeg (p + q + r - 1) (todaRep C p f a b h) := by
    apply subDeg (signDeg ?_ p)
    · have hd := C.comp_deg ha hh.1
      rwa [show p + q - 1 + r = p + q + r - 1 by omega] at hd
    · have hd := C.comp_deg hf.1 hb
      rwa [show p + (q + r - 1) = p + q + r - 1 by omega] at hd
  have coc : IsCocycle C (p + q + r - 1) (todaRep C p f a b h) := by
    refine ⟨deg, ?_⟩
    by_cases hp : p % 2 = 0 <;>
      simp (disch := omega) only [todaRep, DGCat.sub, koszulSign, beq_iff_eq, if_pos, if_neg,
        C.d_add, dn, C.d_comp b hf.1, C.d_comp h ha, hf.2, hh.2, da, db, C.comp_assoc,
        clz, crz, C.zero_add] <;> simp only [←add_form, ←neg_form, ←zero_form, neg_zero, ite_self] <;> abel
  exact ⟨coc, a, b, ha, da, hb, db, coc, coc, subDeg deg deg, C.zero, C.isDeg_zero _,
    by rw [dz, DGCat.sub, C.add_neg_cancel]⟩

set_option maxHeartbeats 2000000 in
theorem bianchi (C : DGCat) (X : Fin 6 → C.Obj) (M : UTMat6 C X)
    (hm : ∀ i j h, C.isDeg 1 (M i j h)) : BianchiIdentity C X M := by
  have leib (i j h) {W : C.Obj} (g : C.Hom W (X j)) :
      C.d (C.comp (M i j h) g) = C.add (C.comp (C.d (M i j h)) g)
        (C.neg (C.comp (M i j h) (C.d g))) := by
    simpa only [koszulSign, show ((1 : Int) % 2 == 0) = false from rfl, Bool.false_eq_true, if_false]
      using C.d_comp g (hm i j h)
  intro i j h
  fin_cases i <;> fin_cases j <;> try omega
  all_goals
    norm_num [utCurv, utSum, utSum.go, DGCat.sub]
    simp only [C.d_add, C.d_sq, dz, leib, C.comp_add_left, C.comp_add_right, C.comp_assoc,
      clz, crz]
    simp only [←add_form, ←neg_form, ←zero_form]
    abel

set_option maxHeartbeats 4000000 in
theorem general (C : DGCat) : TodaJacobiGeneral C := by
  intro X1 X2 X3 X4 X5 X6 p q r s u a b c d e ab bc cd de k1 k4
    ha hb hc hd he hab dab hbc dbc hcd dcd hde dde
  dsimp only
  intro hk1 dk1 hk4 dk4
  let m1 := todaRep C p a ab bc c
  let m2 := todaRep C q b bc cd d
  let m3 := todaRep C r c cd de e
  have b1 := bracket ha hc hab dab hbc dbc
  have b2 := bracket hb hd hbc dbc hcd dcd
  have b3 := bracket hc he hcd dcd hde dde
  have ps1 : C.add (koszulSign C.neg (p + q) (C.comp m1 d))
      (koszulSign C.neg q (C.comp a m2)) = C.d (C.comp ab cd) := by
    by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0 <;>
      simp (disch := omega) only [m1, m2, todaRep, DGCat.sub, koszulSign, beq_iff_eq,
        if_pos, if_neg, C.d_comp cd hab, dab, dcd, C.comp_add_left, C.comp_add_right,
        cln, crn, C.comp_assoc] <;> simp only [←add_form, ←neg_form] <;> abel
  have ps2 : C.add (koszulSign C.neg (q + r) (C.comp m2 e))
      (koszulSign C.neg r (C.comp b m3)) = C.d (C.comp bc de) := by
    by_cases hq : q % 2 = 0 <;> by_cases hr : r % 2 = 0 <;>
      simp (disch := omega) only [m2, m3, todaRep, DGCat.sub, koszulSign, beq_iff_eq,
        if_pos, if_neg, C.d_comp de hbc, dbc, dde, C.comp_add_left, C.comp_add_right,
        cln, crn, C.comp_assoc] <;> simp only [←add_form, ←neg_form] <;> abel
  let k2 := C.sub (koszulSign C.neg q (C.comp ab cd)) (koszulSign C.neg p k1)
  let k3 := C.sub (koszulSign C.neg (q + r) (C.comp bc de)) (koszulSign C.neg q k4)
  have hk2 : C.isDeg (p + q + r + s - 2) k2 := by
    apply subDeg (signDeg ?_ q) (signDeg hk1 p)
    convert C.comp_deg hab hcd using 1 <;> omega
  have hk3 : C.isDeg (q + r + s + u - 2) k3 := by
    apply subDeg (signDeg ?_ (q+r)) (signDeg hk4 q)
    convert C.comp_deg hbc hde using 1 <;> omega
  change C.d k1 = C.comp m1 d at dk1
  change C.d k4 = C.comp b m3 at dk4
  have dk2 : C.d k2 = C.comp a m2 := by
    by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0 <;>
      simp (disch := omega) only [k2, DGCat.sub, koszulSign, beq_iff_eq, if_pos, if_neg,
        C.d_add, dn, dk1, ←ps1] <;> simp only [←add_form, ←neg_form] <;> abel
  have dk3 : C.d k3 = C.comp m2 e := by
    by_cases hq : q % 2 = 0 <;> by_cases hr : r % 2 = 0 <;>
      simp (disch := omega) only [k3, DGCat.sub, koszulSign, beq_iff_eq, if_pos, if_neg,
        C.d_add, dn, dk4, ←ps2] <;> simp only [←add_form, ←neg_form] <;> abel
  have ht1 : C.isDeg (p + q + r - 1 + s - 1) k1 := by convert hk1 using 1 <;> omega
  have ht2 : C.isDeg (p + (q + r + s - 1) - 1) k2 := by convert hk2 using 1 <;> omega
  have ht3 : C.isDeg (q + r + s - 1 + u - 1) k3 := by convert hk3 using 1 <;> omega
  have ht4 : C.isDeg (q + (r + s + u - 1) - 1) k4 := by convert hk4 using 1 <;> omega
  let t1 := todaRep C (p + q + r - 1) m1 k1 de e
  let t2 := todaRep C p a k2 k3 e
  let t3 := todaRep C p a ab k4 m3
  have cancel : C.add (C.add (koszulSign C.neg p t1) t2) (koszulSign C.neg q t3) = C.zero := by
    by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0 <;> by_cases hr : r % 2 = 0 <;>
      simp (disch := omega) only [t1, t2, t3, m1, m3, k2, k3, todaRep, DGCat.sub,
        koszulSign, beq_iff_eq, if_pos, if_neg, C.comp_add_left, C.comp_add_right, cln, crn,
        C.comp_assoc] <;> simp only [←add_form, ←neg_form, ←zero_form] <;> abel
  refine ⟨⟨b1,b2,b3⟩, ⟨ps1,ps2⟩, ⟨k2,k3,hk2,dk2,hk3,dk3,
    bracket b1.1 he ht1 dk1 hde dde, bracket ha he ht2 dk2 ht3 dk3,
    bracket ha b3.1 hab dab ht4 dk4, cancel⟩, ?_⟩
  intro l2 l3 hl2 dl2 hl3 dl3
  refine ⟨C.sub l2 k2, C.sub l3 k3, ⟨subDeg hl2 hk2, ?_⟩,
    ⟨subDeg hl3 hk3, ?_⟩, ?_⟩
  · rw [DGCat.sub, C.d_add, dn, dl2, dk2, C.add_neg_cancel]
  · rw [DGCat.sub, C.d_add, dn, dl3, dk3, C.add_neg_cancel]
  · change C.add (C.add (koszulSign C.neg p t1) (todaRep C p a l2 l3 e))
        (koszulSign C.neg q t3) = _
    by_cases hp : p % 2 = 0 <;>
      simp (disch := omega) only [t2, todaRep, DGCat.sub, koszulSign, beq_iff_eq, if_pos, if_neg,
        C.comp_add_left, C.comp_add_right, cln, crn] at cancel ⊢
    all_goals
      simp only [←add_form, ←neg_form, ←zero_form] at cancel ⊢
      linear_combination (norm := abel) cancel

theorem degreeZero (C : DGCat) : TodaJacobiDegreeZero C := by
  intro X1 X2 X3 X4 X5 X6 a b c d e ab bc cd de k1 k4
    ha hb hc hd he hab dab hbc dbc hcd dcd hde dde
  dsimp only
  intro hk1 dk1 hk4 dk4
  obtain ⟨k2, k3, _, _, _, _, b1, b2, b3, h⟩ :=
    (general C X1 X2 X3 X4 X5 X6 0 0 0 0 0 a b c d e ab bc cd de k1 k4
      ha hb hc hd he hab dab hbc dbc hcd dcd hde dde hk1 dk1 hk4 dk4).2.2.1
  exact ⟨_, _, _, b1, b2, b3, h⟩

def exampleCat : DGCat where
  Obj := Unit
  Hom := fun _ _ => ZMod 9
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  isDeg := fun _ {_ _} _ => True
  isDeg_zero := fun _ => trivial
  isDeg_add := fun _ _ => trivial
  isDeg_neg := fun _ => trivial
  d := fun {_ _} _ => 0
  d_add := fun _ _ => (zero_add 0).symm
  d_sq := fun _ => rfl
  d_deg := fun _ => trivial
  id := fun _ => 1
  id_deg := fun _ => trivial
  d_id := fun _ => rfl
  comp := (· * ·)
  comp_assoc := mul_assoc
  comp_id_left := one_mul
  comp_id_right := mul_one
  comp_add_left := add_mul
  comp_add_right := mul_add
  comp_deg := fun _ _ => trivial
  d_comp := by intros; simp [koszulSign]

theorem witness : NonDegenerateWitness := by
  refine ⟨exampleCat, (), (), (), (), (), (), (3 : ZMod 9), (3 : ZMod 9), (3 : ZMod 9), (3 : ZMod 9), (3 : ZMod 9),
    (0 : ZMod 9), (1 : ZMod 9), (2 : ZMod 9), (0 : ZMod 9),
    (2 : ZMod 9), (0 : ZMod 9), (1 : ZMod 9), (1 : ZMod 9), ?_⟩
  have nb (n : Int) : ¬ IsCoboundary exampleCat n (X := ()) (Y := ()) (3 : ZMod 9) := by
    rintro ⟨_, w, _, hw⟩
    have : (0 : ZMod 9) = 3 := hw
    exact (by decide : (0 : ZMod 9) ≠ 3) this
  have mem (p q r : Int) (f g h a b : ZMod 9)
      (da : (0 : ZMod 9) = f*g) (db : (0 : ZMod 9) = g*h) :
      InTodaBracket exampleCat p q r (W := ()) (X := ()) (Y := ()) (Z := ())
        f g h (todaRep exampleCat p (W := ()) (X := ()) (Y := ()) (Z := ()) f a b h) :=
    bracket ⟨trivial,rfl⟩ ⟨trivial,rfl⟩ trivial da trivial db
  exact ⟨⟨trivial,rfl⟩, nb _, ⟨trivial,rfl⟩, nb _, ⟨trivial,rfl⟩, nb _,
    ⟨trivial,rfl⟩, nb _, ⟨trivial,rfl⟩, nb _, trivial, rfl, trivial, rfl, trivial, rfl,
    trivial, rfl, nb _, nb _, nb _, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl,
    mem (-1) 0 0 3 3 3 2 0 rfl rfl, nb _, mem 0 (-1) 0 3 3 3 0 1 rfl rfl, nb _,
    mem 0 0 (-1) 3 3 3 0 1 rfl rfl, nb _, rfl⟩

end OMA.P_mo_479362
open OMA.P_mo_479362

theorem OMA.solution : type_of% @OMA.S_mo_479362.main :=
  ⟨bianchi, general, degreeZero, witness⟩
