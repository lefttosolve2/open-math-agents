import OMAStatements.S_mo_401778
import Mathlib


namespace OMA.S_mo_401778

section primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

set_option maxHeartbeats 400000 in
lemma primrec_find {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).find? (p a)) := by
  have step : Primrec₂ (fun (a : α) (bs : β × Option β) =>
      bif p a bs.1 then some bs.1 else bs.2) := by
    apply Primrec₂.mk
    exact Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const none) step).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldr_cons, List.find?_cons, ih]
    cases p a b <;> rfl

set_option maxHeartbeats 400000 in
lemma primrec_any {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have step : Primrec₂ (fun (a : α) (bs : β × Bool) => p a bs.1 || bs.2) := by
    apply Primrec₂.mk
    exact Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const false) step).of_eq fun a => ?_
  induction f a <;> simp_all

set_option maxHeartbeats 400000 in
lemma primrec_filter {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have step : Primrec₂ (fun (a : α) (bs : β × List β) =>
      bif p a bs.1 then bs.1 :: bs.2 else bs.2) := by
    apply Primrec₂.mk
    exact Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const []) step).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b L ih =>
    cases h : p a b <;> simp [List.foldr_cons, List.filter_cons, h, ih]

end primrec

set_option maxHeartbeats 400000 in
def enumRaw (b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (List.range b).flatMap fun x => (enumRaw b k).map (List.cons x)

set_option maxHeartbeats 400000 in
lemma primrec_enumRaw : Primrec₂ enumRaw := by
  have hmap : Primrec₂ (fun q : ℕ × (ℕ × List (List ℕ)) => fun x : ℕ =>
      q.2.2.map (List.cons x)) := by
    apply Primrec₂.mk
    exact Primrec.list_map
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  have hstep : Primrec₂ (fun b : ℕ => fun t : ℕ × List (List ℕ) =>
      (List.range b).flatMap (fun x => t.2.map (List.cons x))) :=
    (Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hmap).to₂
  refine (Primrec.nat_rec (Primrec.const [[]]) hstep).of_eq fun b k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp [enumRaw, ih]

set_option maxHeartbeats 400000 in
def rawBound (d : List (ℕ × Bool)) : ℕ :=
  let n := d.length - 1
  let c := d.getD (n-1) (0,false)
  (bif c.2 then n+c.1 else (n-c.1)+(c.1-n)) + 1

set_option maxHeartbeats 400000 in
lemma primrec_rawBound : Primrec rawBound := by
  let n := fun d : List (ℕ × Bool) => d.length-1
  let c := fun d : List (ℕ × Bool) => d.getD (n d-1) (0,false)
  have hn : Primrec n := Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)
  have hc : Primrec c :=
    (Primrec.list_getD (0,false)).comp Primrec.id (Primrec.nat_sub.comp hn (Primrec.const 1))
  apply Primrec.succ.comp
  exact Primrec.cond (Primrec.snd.comp hc) (Primrec.nat_add.comp hn (Primrec.fst.comp hc))
    (Primrec.nat_add.comp (Primrec.nat_sub.comp hn (Primrec.fst.comp hc))
      (Primrec.nat_sub.comp (Primrec.fst.comp hc) hn))


set_option maxHeartbeats 400000 in
def rawExpand {α : Type} (edge : α → ℕ → ℕ → Bool) (x : α × ℕ) (seen : List ℕ) :
    List ℕ :=
  (List.range x.2).filter (fun t =>
    (seen.any fun s => s == t) || (seen.any fun s => edge x.1 s t))

set_option maxHeartbeats 400000 in
def rawReach {α : Type} (edge : α → ℕ → ℕ → Bool) (x : α × ℕ × ℕ) : List ℕ :=
  (rawExpand edge (x.1,x.2.1))^[x.2.1] [x.2.2]

set_option maxHeartbeats 400000 in
lemma primrec_rawExpand {α : Type} [Primcodable α] {edge : α → ℕ → ℕ → Bool}
    (he : Primrec fun q : α × ℕ × ℕ => edge q.1 q.2.1 q.2.2) :
    Primrec₂ (rawExpand edge) := by
  let γ := (α × ℕ) × List ℕ
  have pf : Primrec (fun z : γ => List.range z.1.2) :=
    Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)
  have pg : Primrec (fun z : γ × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have ph : Primrec₂ (fun (z : γ × ℕ) (s : ℕ) => s == z.2) :=
    Primrec.beq.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left)
  have pi : Primrec₂ (fun (z : γ × ℕ) (s : ℕ) => edge z.1.1.1 s z.2) := by
    apply Primrec₂.mk
    exact he.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  exact (primrec_filter pf ((Primrec.or.comp (primrec_any pg ph) (primrec_any pg pi)).to₂)).to₂

set_option maxHeartbeats 400000 in
lemma primrec_rawReach {α : Type} [Primcodable α] {edge : α → ℕ → ℕ → Bool}
    (he : Primrec fun q : α × ℕ × ℕ => edge q.1 q.2.1 q.2.2) :
    Primrec (rawReach edge) := by
  have hN : Primrec (fun x : α × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun x : α × ℕ × ℕ => [x.2.2]) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])
  exact Primrec.nat_iterate hN hs
    ((primrec_rawExpand he).comp₂ ((Primrec.fst.pair hN).comp₂ Primrec₂.left) Primrec₂.right)


set_option maxHeartbeats 400000 in
def rawBuildWith (test : List (ℕ × Bool) → List ℕ → Bool) (data : List (ℕ × Bool)) :
    List ℕ :=
  let n := data.length - 1
  ((enumRaw (rawBound data) (n*n)).find? (test data)).getD []

set_option maxHeartbeats 400000 in
lemma computable_rawBuildWith {test : List (ℕ × Bool) → List ℕ → Bool}
    (ht : Primrec₂ test) : Computable (rawBuildWith test) := by
  have hn : Primrec (fun d : List (ℕ × Bool) => d.length-1) :=
    Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)
  have he : Primrec (fun d : List (ℕ × Bool) =>
      enumRaw (rawBound d) ((d.length-1)*(d.length-1))) :=
    primrec_enumRaw.comp primrec_rawBound (Primrec.nat_mul.comp hn hn)
  exact (Primrec.option_getD.comp (primrec_find he ht) (Primrec.const [])).to_comp

end OMA.S_mo_401778

namespace OMA.S_mo_401778

open scoped BigOperators
open Polynomial

set_option maxHeartbeats 400000 in
/-- A pair encodes the signed difference of two natural numbers. -/
abbrev ZCode := ℕ × ℕ
set_option maxHeartbeats 400000 in
abbrev RawMatrix := List (List ZCode)

set_option maxHeartbeats 400000 in
def zval (x : ZCode) : ℤ := (x.1 : ℤ) - x.2
set_option maxHeartbeats 400000 in
def zadd (x y : ZCode) : ZCode := (x.1+y.1,x.2+y.2)
set_option maxHeartbeats 400000 in
def zneg (x : ZCode) : ZCode := (x.2,x.1)
set_option maxHeartbeats 400000 in
def zmul (x y : ZCode) : ZCode := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
set_option maxHeartbeats 400000 in
def zsub (x y : ZCode) : ZCode := zadd x (zneg y)
set_option maxHeartbeats 400000 in
def zeq (x y : ZCode) : Bool := decide (x.1+y.2 = y.1+x.2)
set_option maxHeartbeats 400000 in
def zzero : ZCode := (0,0)
set_option maxHeartbeats 400000 in
def zone : ZCode := (1,0)
set_option maxHeartbeats 400000 in
def znat (m : ℕ) : ZCode := (m,0)

set_option maxHeartbeats 400000 in
@[simp] lemma zval_zero : zval zzero = 0 := by rfl
set_option maxHeartbeats 400000 in
@[simp] lemma zval_one : zval zone = 1 := by rfl
set_option maxHeartbeats 400000 in
@[simp] lemma zval_znat (m : ℕ) : zval (znat m) = m := by simp [zval, znat]
set_option maxHeartbeats 400000 in
@[simp] lemma zval_add (x y : ZCode) : zval (zadd x y) = zval x + zval y := by
  simp [zval, zadd]; ring
set_option maxHeartbeats 400000 in
@[simp] lemma zval_neg (x : ZCode) : zval (zneg x) = -zval x := by
  simp [zval, zneg]
set_option maxHeartbeats 400000 in
@[simp] lemma zval_sub (x y : ZCode) : zval (zsub x y) = zval x - zval y := by
  simp [zsub, sub_eq_add_neg]
set_option maxHeartbeats 400000 in
@[simp] lemma zval_mul (x y : ZCode) : zval (zmul x y) = zval x * zval y := by
  simp [zval, zmul]; ring

set_option maxHeartbeats 400000 in
@[simp] lemma zeq_eq (x y : ZCode) : zeq x y = true ↔ zval x = zval y := by
  simp [zeq,zval]; omega

set_option maxHeartbeats 400000 in
lemma primrec_zadd : Primrec₂ zadd :=
  (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

set_option maxHeartbeats 400000 in
lemma primrec_zneg : Primrec zneg := Primrec.snd.pair Primrec.fst

set_option maxHeartbeats 400000 in
lemma primrec_zmul : Primrec₂ zmul := by
  let a : ZCode × ZCode → ℕ := fun q => q.1.1
  let b : ZCode × ZCode → ℕ := fun q => q.1.2
  let c : ZCode × ZCode → ℕ := fun q => q.2.1
  let d : ZCode × ZCode → ℕ := fun q => q.2.2
  have ha : Primrec a := Primrec.fst.comp Primrec.fst
  have hb : Primrec b := Primrec.snd.comp Primrec.fst
  have hc : Primrec c := Primrec.fst.comp Primrec.snd
  have hd : Primrec d := Primrec.snd.comp Primrec.snd
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc)
      (Primrec.nat_mul.comp hb hd)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd)
      (Primrec.nat_mul.comp hb hc))

set_option maxHeartbeats 400000 in
lemma primrec_zsub : Primrec₂ zsub :=
  primrec_zadd.comp Primrec.fst (primrec_zneg.comp Primrec.snd)

set_option maxHeartbeats 400000 in
lemma primrec_zeq : Primrec₂ zeq := by
  apply Primrec₂.mk
  have hu : Primrec (fun q : ZCode × ZCode => q.1.1+q.2.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  have hv : Primrec (fun q : ZCode × ZCode => q.2.1+q.1.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  exact (Primrec.eq.comp hu hv).decide

set_option maxHeartbeats 400000 in
lemma primrec_znat : Primrec znat := Primrec.id.pair (Primrec.const 0)

set_option maxHeartbeats 400000 in
def zsum (l : List ZCode) : ZCode := l.foldr zadd zzero
set_option maxHeartbeats 400000 in
def zprod (l : List ZCode) : ZCode := l.foldr zmul zone

set_option maxHeartbeats 400000 in
@[simp] lemma zval_sum (l : List ZCode) : zval (zsum l) = (l.map zval).sum := by
  induction l <;> simp_all [zsum]

set_option maxHeartbeats 400000 in
@[simp] lemma zval_prod (l : List ZCode) : zval (zprod l) = (l.map zval).prod := by
  induction l <;> simp_all [zprod]

set_option maxHeartbeats 400000 in
lemma primrec_zsum : Primrec zsum :=
  Primrec.list_foldr Primrec.id (Primrec.const zzero)
    ((primrec_zadd.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right)))

set_option maxHeartbeats 400000 in
lemma primrec_zprod : Primrec zprod :=
  Primrec.list_foldr Primrec.id (Primrec.const zone)
    ((primrec_zmul.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right)))

set_option maxHeartbeats 400000 in
def zrange {α : Type} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f

set_option maxHeartbeats 400000 in
lemma primrec_zrange {α β : Type} [Primcodable α] [Primcodable β] {n : α → ℕ}
    {f : α → ℕ → β} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => zrange (n a) (f a) :=
  Primrec.list_map (Primrec.list_range.comp hn) hf


set_option maxHeartbeats 400000 in
def rawEncodeCoeff (c : ℕ × Bool) : ZCode :=
  bif c.2 then zneg (znat c.1) else znat c.1

set_option maxHeartbeats 400000 in
lemma primrec_encodeCoeff : Primrec rawEncodeCoeff :=
  Primrec.cond Primrec.snd (primrec_zneg.comp (primrec_znat.comp Primrec.fst))
    (primrec_znat.comp Primrec.fst)

set_option maxHeartbeats 400000 in
lemma primrec_natPow : Primrec₂ (fun (x k : ℕ) => x^k) := by
  have h : Primrec₂ (fun (x : ℕ) (r : ℕ × ℕ) => r.2*x) :=
    Primrec.nat_mul.comp₂ (Primrec.snd.comp₂ Primrec₂.right) Primrec₂.left
  refine (Primrec.nat_rec (Primrec.const 1) h).of_eq fun x k => ?_
  induction k <;> simp_all [pow_succ]

set_option maxHeartbeats 400000 in
def rawInputEval (L : List (ℕ × Bool)) (t : ℕ) : ZCode :=
  zsum (zrange L.length fun i => zmul (rawEncodeCoeff (L.getD i (0,false))) (znat (t^i)))

set_option maxHeartbeats 400000 in
lemma primrec_rawInputEval : Primrec₂ rawInputEval := by
  apply Primrec₂.mk
  apply primrec_zsum.comp
  apply primrec_zrange (Primrec.list_length.comp Primrec.fst)
  apply Primrec₂.mk
  let γ := (List (ℕ × Bool) × ℕ) × ℕ
  have hl : Primrec (fun x : γ => x.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun x : γ => x.1.2) := Primrec.snd.comp Primrec.fst
  exact primrec_zmul.comp
    (primrec_encodeCoeff.comp ((Primrec.list_getD (0,false)).comp hl Primrec.snd))
    (primrec_znat.comp (primrec_natPow.comp ht Primrec.snd))

set_option maxHeartbeats 400000 in
def numericCoefficientData (p : ℤ[X]) : List (ℕ × Bool) :=
  (List.range (p.natDegree+1)).map (fun i => ((p.coeff i).natAbs, decide (p.coeff i < 0)))

set_option maxHeartbeats 400000 in
private lemma zval_encodeCoeff (x : ℤ) :
    zval (rawEncodeCoeff (x.natAbs, decide (x < 0))) = x := by
  cases x with
  | ofNat a =>
    have h : ¬ ((a : ℤ) < 0) := not_lt_of_ge (Int.natCast_nonneg a)
    simp [rawEncodeCoeff, h]
  | negSucc a =>
    have h : Int.negSucc a < 0 := by omega
    simp only [rawEncodeCoeff, h, decide_true, Bool.cond_true, zval_neg, zval_znat]
    rfl

set_option maxHeartbeats 400000 in
private lemma list_range_sum_finset (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

set_option maxHeartbeats 400000 in
lemma zval_rawInputEval (p : ℤ[X]) (t : ℕ) :
    zval (rawInputEval (numericCoefficientData p) t) = p.eval (t : ℤ) := by
  rw [Polynomial.eval_eq_sum_range]
  simp only [rawInputEval, zrange, zval_sum, List.map_map, Function.comp_def,
    list_range_sum_finset, zval_mul, zval_znat, Nat.cast_pow]
  have hlen : (numericCoefficientData p).length = p.natDegree+1 := by
    simp [numericCoefficientData]
  rw [hlen]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i < (numericCoefficientData p).length := by simpa [hlen] using Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ _ h]
  simp only [numericCoefficientData, List.getElem_map, List.getElem_range, zval_encodeCoeff]


end OMA.S_mo_401778


namespace OMA.S_mo_401778

open scoped BigOperators
open Matrix

set_option maxHeartbeats 400000 in
def makeRaw (n : ℕ) (f : ℕ → ℕ → ZCode) : RawMatrix :=
  zrange n fun i => zrange n (f i)

set_option maxHeartbeats 400000 in
lemma primrec_makeRaw {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ → ZCode}
    (hn : Primrec n) (hf : Primrec fun q : α × ℕ × ℕ => f q.1 q.2.1 q.2.2) :
    Primrec (fun a => makeRaw (n a) (f a)) := by
  apply primrec_zrange hn
  apply Primrec₂.mk
  apply primrec_zrange (hn.comp Primrec.fst)
  apply Primrec₂.mk
  exact hf.comp ((Primrec.fst.comp Primrec.fst).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

set_option maxHeartbeats 400000 in
def rat (M : RawMatrix) (i j : ℕ) : ZCode :=
  (M.getD i []).getD j zzero

set_option maxHeartbeats 400000 in
lemma primrec_rat : Primrec fun q : RawMatrix × ℕ × ℕ => rat q.1 q.2.1 q.2.2 :=
  (Primrec.list_getD zzero).comp
    ((Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

set_option maxHeartbeats 400000 in
def evalRaw (n : ℕ) (M : RawMatrix) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => zval (rat M i.val j.val)

set_option maxHeartbeats 400000 in
lemma rat_makeRaw {n : ℕ} (f : ℕ → ℕ → ZCode) (i j : Fin n) :
    rat (makeRaw n f) i.val j.val = f i.val j.val := by
  have hi : i.val < (zrange n fun i => zrange n (f i)).length := by simpa [zrange] using i.isLt
  unfold rat makeRaw
  rw [List.getD_eq_getElem _ _ hi]
  simp only [zrange, List.getElem_map, List.getElem_range]
  have hj : j.val < ((List.range n).map (f i.val)).length := by simpa using j.isLt
  rw [List.getD_eq_getElem _ _ hj]
  simp

set_option maxHeartbeats 400000 in
def rawZero (n : ℕ) : RawMatrix := makeRaw n fun _ _ => zzero
set_option maxHeartbeats 400000 in
def rawOne (n : ℕ) : RawMatrix := makeRaw n fun i j => if i = j then zone else zzero

set_option maxHeartbeats 400000 in
def rawAdd (n : ℕ) (A B : RawMatrix) : RawMatrix :=
  makeRaw n fun i j => zadd (rat A i j) (rat B i j)

set_option maxHeartbeats 400000 in
def rawMul (n : ℕ) (A B : RawMatrix) : RawMatrix :=
  makeRaw n fun i j => zsum (zrange n fun k => zmul (rat A i k) (rat B k j))

set_option maxHeartbeats 400000 in
@[simp] lemma evalRaw_zero (n : ℕ) : evalRaw n (rawZero n) = 0 := by
  ext i j
  simp [evalRaw, rawZero, rat_makeRaw]
set_option maxHeartbeats 400000 in
@[simp] lemma evalRaw_one (n : ℕ) : evalRaw n (rawOne n) = 1 := by
  ext i j
  simp only [evalRaw, rawOne, rat_makeRaw, Matrix.one_apply, ← Fin.val_inj]
  split <;> simp
set_option maxHeartbeats 400000 in
@[simp] lemma evalRaw_add (n : ℕ) (A B : RawMatrix) :
    evalRaw n (rawAdd n A B) = evalRaw n A + evalRaw n B := by
  ext i j
  simp [evalRaw, rawAdd, rat_makeRaw]

set_option maxHeartbeats 400000 in
lemma list_range_sum_equiv (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Fin.sum_univ_castSucc, ih]
    rfl

set_option maxHeartbeats 400000 in
@[simp] lemma evalRaw_mul (n : ℕ) (A B : RawMatrix) :
    evalRaw n (rawMul n A B) = evalRaw n A * evalRaw n B := by
  ext i j
  simp [evalRaw, rawMul, rat_makeRaw, Matrix.mul_apply, zrange, List.map_map,
    Function.comp_def, list_range_sum_equiv]

set_option maxHeartbeats 400000 in
lemma primrec_rawZero : Primrec rawZero := primrec_makeRaw Primrec.id (Primrec.const zzero)
set_option maxHeartbeats 400000 in
lemma primrec_rawOne : Primrec rawOne := by
  refine primrec_makeRaw Primrec.id ?_
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.const zone) (Primrec.const zzero)
set_option maxHeartbeats 400000 in
lemma primrec_rawAdd : Primrec fun t : ℕ × RawMatrix × RawMatrix => rawAdd t.1 t.2.1 t.2.2 := by
  apply primrec_makeRaw Primrec.fst
  let a : (ℕ × RawMatrix × RawMatrix) × ℕ × ℕ → RawMatrix := fun q => q.1.2.1
  let b : (ℕ × RawMatrix × RawMatrix) × ℕ × ℕ → RawMatrix := fun q => q.1.2.2
  have ha : Primrec a := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec b := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact primrec_zadd.comp (primrec_rat.comp (ha.pair Primrec.snd))
    (primrec_rat.comp (hb.pair Primrec.snd))
end OMA.S_mo_401778


namespace OMA.S_mo_401778
open scoped BigOperators
open Matrix
set_option maxHeartbeats 400000 in
lemma primrec_rawMul : Primrec fun t : ℕ × RawMatrix × RawMatrix => rawMul t.1 t.2.1 t.2.2 := by
  let α := ℕ × RawMatrix × RawMatrix
  let g (x : α × ℕ × ℕ) (k : ℕ) :=
    zmul (rat x.1.2.1 x.2.1 k) (rat x.1.2.2 k x.2.2)
  have hg : Primrec₂ g := by
    apply Primrec₂.mk
    let γ := ((ℕ × RawMatrix × RawMatrix) × ℕ × ℕ) × ℕ
    have ha : Primrec (fun q : γ => q.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hb : Primrec (fun q : γ => q.1.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hi : Primrec (fun q : γ => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hj : Primrec (fun q : γ => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    exact primrec_zmul.comp (primrec_rat.comp (ha.pair (hi.pair Primrec.snd)))
      (primrec_rat.comp (hb.pair (Primrec.snd.pair hj)))
  have hn : Primrec (fun x : α × ℕ × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  have hlist : Primrec (fun x : α × ℕ × ℕ => zrange x.1.1 (g x)) := primrec_zrange hn hg
  have hsum : Primrec (fun x : α × ℕ × ℕ => zsum (zrange x.1.1 (g x))) :=
    primrec_zsum.comp hlist
  exact primrec_makeRaw Primrec.fst hsum


end OMA.S_mo_401778


namespace OMA.S_mo_401778
open scoped BigOperators
open Matrix
set_option maxHeartbeats 400000 in
def rawCartState (n : ℕ) (A : RawMatrix) : ℕ → RawMatrix × RawMatrix
  | 0 => (rawZero n,rawOne n)
  | k+1 =>
    let s := rawCartState n A k
    (rawAdd n s.1 s.2,rawMul n s.2 A)

set_option maxHeartbeats 400000 in
def rawCartan (n : ℕ) (A : RawMatrix) : RawMatrix := (rawCartState n A (n+1)).1

set_option maxHeartbeats 400000 in
lemma evalRaw_cartState (n : ℕ) (A : RawMatrix) (k : ℕ) :
    (evalRaw n (rawCartState n A k).1,evalRaw n (rawCartState n A k).2) =
      ((∑ l ∈ Finset.range k, (evalRaw n A)^l),(evalRaw n A)^k) := by
  induction k with
  | zero => simp [rawCartState]
  | succ k ih =>
    simp only [rawCartState, evalRaw_add, evalRaw_mul, Finset.sum_range_succ, pow_succ]
    have h₁ := congrArg Prod.fst ih
    have h₂ := congrArg Prod.snd ih
    simp only [Prod.fst, Prod.snd] at h₁ h₂
    rw [h₁,h₂]

set_option maxHeartbeats 400000 in
lemma primrec_cartState :
    Primrec₂ (fun q : ℕ × RawMatrix => fun k => rawCartState q.1 q.2 k) := by
  have hi : Primrec (fun q : ℕ × RawMatrix => (rawZero q.1,rawOne q.1)) :=
    (primrec_rawZero.comp Primrec.fst).pair (primrec_rawOne.comp Primrec.fst)
  have hs : Primrec₂ (fun q : ℕ × RawMatrix => fun s : ℕ × RawMatrix × RawMatrix =>
      (rawAdd q.1 s.2.1 s.2.2,rawMul q.1 s.2.2 q.2)) := by
    apply Primrec₂.mk
    let γ := (ℕ × RawMatrix) × ℕ × RawMatrix × RawMatrix
    have hn : Primrec (fun q : γ => q.1.1) := Primrec.fst.comp Primrec.fst
    have ha : Primrec (fun q : γ => q.1.2) := Primrec.snd.comp Primrec.fst
    have hp : Primrec (fun q : γ => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hq : Primrec (fun q : γ => q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hadd : Primrec (fun q : γ => rawAdd q.1.1 q.2.2.1 q.2.2.2) :=
      primrec_rawAdd.comp (hn.pair (hp.pair hq))
    have hargs : Primrec (fun q : γ => (q.1.1,q.2.2.2,q.1.2)) := hn.pair (hq.pair ha)
    have hmul : Primrec (fun q : γ => rawMul q.1.1 q.2.2.2 q.1.2) := by
      exact Primrec.comp (f := fun t : ℕ × RawMatrix × RawMatrix => rawMul t.1 t.2.1 t.2.2)
        (g := fun q : γ => (q.1.1,q.2.2.2,q.1.2)) primrec_rawMul hargs
    exact hadd.pair hmul
  apply (Primrec.nat_rec hi hs).of_eq
  intro q k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [rawCartState,ih]

set_option maxHeartbeats 400000 in
lemma primrec_rawCartan : Primrec₂ rawCartan :=
  Primrec.fst.comp (primrec_cartState.comp Primrec.id (Primrec.succ.comp Primrec.fst))



end OMA.S_mo_401778


namespace OMA.S_mo_401778
open scoped BigOperators
open Matrix
set_option maxHeartbeats 400000 in
def rawTrans (n : ℕ) (A : RawMatrix) : RawMatrix :=
  makeRaw n fun i j => rat A j i

set_option maxHeartbeats 400000 in
def rawSub (n : ℕ) (A B : RawMatrix) : RawMatrix :=
  makeRaw n fun i j => zsub (rat A i j) (rat B i j)

set_option maxHeartbeats 400000 in
def rawCox (n : ℕ) (A : RawMatrix) : RawMatrix :=
  rawMul n (rawSub n A (rawOne n)) (rawTrans n (rawCartan n A))

set_option maxHeartbeats 400000 in
def rawLetterMatrix (n t : ℕ) (A : RawMatrix) : RawMatrix :=
  rawSub n (makeRaw n fun i j => if i = j then znat t else zzero) (rawCox n A)

set_option maxHeartbeats 400000 in
@[simp] lemma evalRaw_sub (n : ℕ) (A B : RawMatrix) :
    evalRaw n (rawSub n A B) = evalRaw n A - evalRaw n B := by
  ext i j
  simp [evalRaw, rawSub, rat_makeRaw]
set_option maxHeartbeats 400000 in
@[simp] lemma evalRaw_trans (n : ℕ) (A : RawMatrix) :
    evalRaw n (rawTrans n A) = (evalRaw n A)ᵀ := by
  ext i j
  simp [evalRaw, rawTrans, rat_makeRaw]
set_option maxHeartbeats 400000 in
lemma evalRaw_cartan (n : ℕ) (A : RawMatrix) :
    evalRaw n (rawCartan n A) = ∑ l ∈ Finset.range (n+1), (evalRaw n A)^l :=
  congrArg Prod.fst (evalRaw_cartState n A (n+1))
set_option maxHeartbeats 400000 in
lemma evalRaw_letterMatrix (n t : ℕ) (A : RawMatrix) :
    evalRaw n (rawLetterMatrix n t A) =
      Matrix.scalar (Fin n) (t:ℤ) -
        (evalRaw n A - 1) * (∑ l ∈ Finset.range (n+1), (evalRaw n A)^l)ᵀ := by
  simp only [rawLetterMatrix, evalRaw_sub, rawCox, evalRaw_mul, evalRaw_one, evalRaw_trans,
    evalRaw_cartan]
  congr 1
  ext i j
  simp only [evalRaw, rat_makeRaw, Matrix.scalar_apply, Matrix.diagonal_apply, ← Fin.val_inj]
  split <;> simp

set_option maxHeartbeats 400000 in
lemma primrec_rawTrans :
    Primrec₂ rawTrans := by
  apply Primrec₂.mk
  apply primrec_makeRaw Primrec.fst
  exact primrec_rat.comp ((Primrec.snd.comp Primrec.fst).pair
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)))

set_option maxHeartbeats 400000 in
lemma primrec_rawSub :
    Primrec fun t : ℕ × RawMatrix × RawMatrix => rawSub t.1 t.2.1 t.2.2 := by
  apply primrec_makeRaw Primrec.fst
  let a : (ℕ × RawMatrix × RawMatrix) × ℕ × ℕ → RawMatrix := fun q => q.1.2.1
  let b : (ℕ × RawMatrix × RawMatrix) × ℕ × ℕ → RawMatrix := fun q => q.1.2.2
  have ha : Primrec a := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec b := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact primrec_zsub.comp (primrec_rat.comp (ha.pair Primrec.snd))
    (primrec_rat.comp (hb.pair Primrec.snd))

set_option maxHeartbeats 400000 in
lemma primrec_rawCox : Primrec₂ rawCox := by
  apply Primrec₂.mk
  let α := ℕ × RawMatrix
  have ha : Primrec (fun q : α => (q.1,q.2,rawOne q.1)) :=
    Primrec.fst.pair (Primrec.snd.pair (primrec_rawOne.comp Primrec.fst))
  have hsub : Primrec (fun q : α => rawSub q.1 q.2 (rawOne q.1)) :=
    Primrec.comp (f := fun q : ℕ × RawMatrix × RawMatrix => rawSub q.1 q.2.1 q.2.2)
      (g := fun q : α => (q.1,q.2,rawOne q.1)) primrec_rawSub ha
  have hcart : Primrec (fun q : α => rawCartan q.1 q.2) := primrec_rawCartan
  have htrans : Primrec (fun q : α => rawTrans q.1 (rawCartan q.1 q.2)) :=
    primrec_rawTrans.comp (g := fun q : α => q.1) (h := fun q : α => rawCartan q.1 q.2)
      Primrec.fst hcart
  have hargs : Primrec (fun q : α => (q.1,rawSub q.1 q.2 (rawOne q.1),rawTrans q.1 (rawCartan q.1 q.2))) :=
    Primrec.fst.pair (hsub.pair htrans)
  exact Primrec.comp (f := fun q : ℕ × RawMatrix × RawMatrix => rawMul q.1 q.2.1 q.2.2)
    (g := fun q : α => (q.1,rawSub q.1 q.2 (rawOne q.1),rawTrans q.1 (rawCartan q.1 q.2)))
    primrec_rawMul hargs

set_option maxHeartbeats 400000 in
lemma primrec_rawLetterMatrix :
    Primrec (fun q : ℕ × ℕ × RawMatrix => rawLetterMatrix q.1 q.2.1 q.2.2) := by
  have ht : Primrec (fun q : ℕ × ℕ × RawMatrix => makeRaw q.1
        (fun i j => if i = j then znat q.2.1 else zzero)) := by
    apply primrec_makeRaw Primrec.fst
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (primrec_znat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const zzero)
  let α := ℕ × ℕ × RawMatrix
  have hc : Primrec (fun q : α => rawCox q.1 q.2.2) :=
    primrec_rawCox.comp (g := fun q : α => q.1) (h := fun q : α => q.2.2)
      Primrec.fst (Primrec.snd.comp Primrec.snd)
  let g (q : α) := (q.1, makeRaw q.1 (fun i j => if i = j then znat q.2.1 else zzero),
    rawCox q.1 q.2.2)
  have hg : Primrec g := Primrec.fst.pair (ht.pair hc)
  exact Primrec.comp (f := fun q : ℕ × RawMatrix × RawMatrix => rawSub q.1 q.2.1 q.2.2)
    (g := g) primrec_rawSub hg


end OMA.S_mo_401778


namespace OMA.S_mo_401778

set_option maxHeartbeats 400000 in
def rawSign (n : ℕ) (s : List ℕ) : ZCode :=
  zprod (zrange n fun i => zprod (zrange n fun j =>
    if j < i ∧ s.getD i 0 ≤ s.getD j 0 then zneg zone else zone))

set_option maxHeartbeats 400000 in
def rawTerm (n : ℕ) (A : RawMatrix) (s : List ℕ) : ZCode :=
  zmul (rawSign n s) (zprod (zrange n fun i => rat A (s.getD i 0) i))

set_option maxHeartbeats 400000 in
def rawDetFromPerms (n : ℕ) (A : RawMatrix) (L : List (List ℕ)) : ZCode :=
  zsum (L.map (rawTerm n A))

set_option maxHeartbeats 400000 in
private lemma primrec_zrangeProd {α : Type} [Primcodable α] {n : α → ℕ}
    {f : α → ℕ → ZCode} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => zprod (zrange (n a) (f a))) :=
  primrec_zprod.comp (primrec_zrange hn hf)

set_option maxHeartbeats 400000 in
lemma primrec_rawSign : Primrec₂ rawSign := by
  let α := ℕ × List ℕ
  let γ := (α × ℕ) × ℕ
  have hs : Primrec (fun q : γ => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun q : γ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun q : γ => q.2) := Primrec.snd
  let f (a : α × ℕ) (j : ℕ) : ZCode :=
    if j < a.2 ∧ a.1.2.getD a.2 0 ≤ a.1.2.getD j 0 then zneg zone else zone
  have hf : Primrec₂ f :=
    Primrec.ite ((Primrec.nat_lt.comp hj hi).and (Primrec.nat_le.comp
      ((Primrec.list_getD 0).comp hs hi) ((Primrec.list_getD 0).comp hs hj)))
      (Primrec.const (zneg zone)) (Primrec.const zone)
  have hg : Primrec (fun a : α × ℕ => zprod (zrange a.1.1 (f a))) :=
    primrec_zrangeProd (Primrec.fst.comp Primrec.fst) hf
  exact primrec_zrangeProd Primrec.fst hg.to₂

set_option maxHeartbeats 400000 in
lemma primrec_rawTerm :
    Primrec (fun q : ℕ × RawMatrix × List ℕ => rawTerm q.1 q.2.1 q.2.2) := by
  let α := ℕ × RawMatrix × List ℕ
  let γ := α × ℕ
  have ha : Primrec (fun q : γ => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun q : γ => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have he : Primrec₂ (fun (q : α) i => rat q.2.1 (q.2.2.getD i 0) i) :=
    (primrec_rat.comp (ha.pair (((Primrec.list_getD 0).comp hs Primrec.snd).pair Primrec.snd))).to₂
  exact primrec_zmul.comp (primrec_rawSign.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    (primrec_zrangeProd Primrec.fst he)

set_option maxHeartbeats 400000 in
lemma primrec_rawDetFromPerms :
    Primrec (fun q : ℕ × RawMatrix × List (List ℕ) => rawDetFromPerms q.1 q.2.1 q.2.2) := by
  let α := ℕ × RawMatrix × List (List ℕ)
  let γ := α × List ℕ
  have hq : Primrec (fun q : γ => (q.1.1,q.1.2.1,q.2)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  have ht : Primrec₂ (fun (q : α) s => rawTerm q.1 q.2.1 s) :=
    (primrec_rawTerm.comp hq).to₂
  have hm : Primrec (fun q : α => q.2.2.map (rawTerm q.1 q.2.1)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.snd) ht
  exact primrec_zsum.comp hm

set_option maxHeartbeats 400000 in
def rawPermOK (n : ℕ) (v : List ℕ) : Bool :=
  !((List.range n).any fun i => (List.range n).any fun j =>
    !(i == j) && (v.getD i 0 == v.getD j 0))

set_option maxHeartbeats 400000 in
def rawPermList (n : ℕ) : List (List ℕ) := (enumRaw n n).filter (rawPermOK n)

set_option maxHeartbeats 400000 in
def rawDet (n : ℕ) (A : RawMatrix) : ZCode := rawDetFromPerms n A (rawPermList n)

set_option maxHeartbeats 400000 in
lemma primrec_rawPermOK : Primrec₂ rawPermOK := by
  let α := ℕ × List ℕ
  let γ := (α × ℕ) × ℕ
  have hl : Primrec (fun x : γ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun x : γ => x.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun x : γ => x.2) := Primrec.snd
  let f (q : α × ℕ) j := !(q.2 == j) && (q.1.2.getD q.2 0 == q.1.2.getD j 0)
  have hf : Primrec₂ f :=
    (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp hi hj))
      (Primrec.beq.comp ((Primrec.list_getD 0).comp hl hi) ((Primrec.list_getD 0).comp hl hj))).to₂
  have he : Primrec (fun q : α × ℕ => (List.range q.1.1).any (f q)) :=
    primrec_any (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hf
  exact Primrec.not.comp (primrec_any (Primrec.list_range.comp Primrec.fst) he.to₂)

set_option maxHeartbeats 400000 in
lemma primrec_rawPermList : Primrec rawPermList :=
  primrec_filter (primrec_enumRaw.comp Primrec.id Primrec.id) primrec_rawPermOK

set_option maxHeartbeats 650000 in
set_option maxHeartbeats 400000 in
lemma primrec_rawDet : Primrec₂ rawDet := by
  let α := ℕ × RawMatrix
  have hn : Primrec (fun q : α => q.1) := Primrec.fst
  have hA : Primrec (fun q : α => q.2) := Primrec.snd
  have hs : Primrec (fun q : α => rawPermList q.1) := primrec_rawPermList.comp hn
  have hp : Primrec (fun q : α => (q.1,q.2,rawPermList q.1)) := hn.pair (hA.pair hs)
  exact (Primrec.comp
    (f := fun t : ℕ × RawMatrix × List (List ℕ) => rawDetFromPerms t.1 t.2.1 t.2.2)
    (g := fun q : ℕ × RawMatrix => (q.1,q.2,rawPermList q.1))
    primrec_rawDetFromPerms hp).of_eq fun q => rfl

end OMA.S_mo_401778


namespace OMA.S_mo_401778
open scoped BigOperators
open Matrix
set_option maxHeartbeats 400000 in
lemma list_range_prod_equiv (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [Fin.prod_univ_castSucc, ih]
    rfl

set_option maxHeartbeats 400000 in
def permEncoding {n : ℕ} (s : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (s i).val

set_option maxHeartbeats 400000 in
private lemma get_permEncoding {n : ℕ} (s : Equiv.Perm (Fin n)) (i : Fin n) :
    (permEncoding s).getD i.val 0 = (s i).val := by
  have hi : i.val < (permEncoding s).length := by simpa [permEncoding] using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  simp [permEncoding]

set_option maxHeartbeats 400000 in
lemma zval_rawSign {n : ℕ} (s : Equiv.Perm (Fin n)) :
    zval (rawSign n (permEncoding s)) = (Equiv.Perm.sign s : ℤ) := by
  simp only [rawSign, zval_prod, zrange, List.map_map, Function.comp_def, list_range_prod_equiv]
  simp only [get_permEncoding]
  rw [s.sign_eq_prod_prod_Iio, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Units.coe_prod]
  have hsub : Finset.Iio i ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · apply Finset.prod_congr rfl
    intro j hj
    have hji : j < i := Finset.mem_Iio.mp hj
    change j.val < i.val at hji
    by_cases h : s j < s i
    · have h' : ¬ (s i).val ≤ (s j).val := not_le.mpr h
      simp [h,h',hji]
    · have h' : (s i).val ≤ (s j).val := le_of_not_gt h
      simp [h,h',hji]
  · intro j _ hj
    have hn : ¬ j.val < i.val := fun h => hj (Finset.mem_Iio.mpr h)
    simp [hn]

set_option maxHeartbeats 400000 in
lemma zval_rawTerm {n : ℕ} (A : RawMatrix) (s : Equiv.Perm (Fin n)) :
    zval (rawTerm n A (permEncoding s)) =
      (Equiv.Perm.sign s : ℤ) * ∏ i : Fin n, evalRaw n A (s i) i := by
  simp only [rawTerm, zval_mul,zval_rawSign,zval_prod,zrange,List.map_map,Function.comp_def,
    list_range_prod_equiv,evalRaw,get_permEncoding]


set_option maxHeartbeats 400000 in
private lemma mem_enumRaw_iff (b n : ℕ) (v : List ℕ) :
    v ∈ enumRaw b n ↔ v.length = n ∧ ∀ x ∈ v, x < b := by
  induction n generalizing v with
  | zero => cases v <;> simp [enumRaw]
  | succ n ih =>
    cases v with
    | nil => simp [enumRaw]
    | cons a v =>
      simp only [enumRaw, List.mem_flatMap, List.mem_map, List.mem_range, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨x,hx,v',hv',hxa,hvv⟩
        subst x
        subst v'
        obtain ⟨hlen, hall⟩ := (ih v).mp hv'
        exact ⟨hlen, hx, hall⟩
      · rintro ⟨hlen, ha, hall⟩
        exact ⟨a,ha,v,(ih v).mpr ⟨hlen,hall⟩,rfl,rfl⟩

set_option maxHeartbeats 400000 in
private lemma nodup_enumRaw (b n : ℕ) : (enumRaw b n).Nodup := by
  induction n with
  | zero => simp [enumRaw]
  | succ n ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun a _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    refine List.nodup_range.imp (fun {x y} hxy => ?_)
    intro l hlx hly
    obtain ⟨lx,_,h₁⟩ := List.mem_map.mp hlx
    obtain ⟨ly,_,h₂⟩ := List.mem_map.mp hly
    exact hxy (List.cons.inj (h₁.trans h₂.symm)).1

set_option maxHeartbeats 400000 in
private lemma rawPermOK_iff (n : ℕ) (v : List ℕ) :
    rawPermOK n v = true ↔ ∀ i j : Fin n,
      v.getD i.val 0 = v.getD j.val 0 → i = j := by
  rw [rawPermOK, Bool.not_eq_true', List.any_eq_false]
  constructor
  · intro h i j hij
    by_contra hne
    apply h i.val (List.mem_range.mpr i.isLt)
    apply List.any_eq_true.mpr
    have hv : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    refine ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq]
    exact ⟨hv,hij⟩
  · intro h i hi hbad
    obtain ⟨j,hj,hb⟩ := List.any_eq_true.mp hbad
    have hn : i ≠ j ∧ v.getD i 0 = v.getD j 0 := by simpa using hb
    exact hn.1 (congrArg Fin.val (h ⟨i,List.mem_range.mp hi⟩ ⟨j,List.mem_range.mp hj⟩ hn.2))

set_option maxHeartbeats 400000 in
private lemma permEncoding_injective {n : ℕ} : Function.Injective (@permEncoding n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  apply Fin.ext
  simpa only [get_permEncoding] using congrArg (fun l : List ℕ => l.getD i.val 0) h

set_option maxHeartbeats 400000 in
lemma permEncoding_mem_rawPermList {n : ℕ} (s : Equiv.Perm (Fin n)) :
    permEncoding s ∈ rawPermList n := by
  apply List.mem_filter.mpr
  constructor
  · apply (mem_enumRaw_iff n n _).mpr
    constructor
    · simp [permEncoding]
    · intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact (s i).isLt
  · apply (rawPermOK_iff _ _).mpr
    intro i j h
    exact s.injective (Fin.ext (by simpa only [get_permEncoding] using h))

set_option maxHeartbeats 400000 in
lemma exists_permEncoding_of_mem_rawPermList {n : ℕ} {v : List ℕ}
    (hv : v ∈ rawPermList n) : ∃ s : Equiv.Perm (Fin n), permEncoding s = v := by
  obtain ⟨h₀,h₁⟩ := List.mem_filter.mp hv
  obtain ⟨hlen,hmem⟩ := (mem_enumRaw_iff _ _ _).mp h₀
  have hindex (i : Fin n) : i.val < v.length := by simpa [hlen] using i.isLt
  let f (i : Fin n) : Fin n := ⟨v.getD i.val 0, by
    rw [List.getD_eq_getElem _ _ (hindex i)]
    exact hmem _ (List.getElem_mem (hindex i))⟩
  have hinj : Function.Injective f :=
    fun i j h => (rawPermOK_iff _ _).1 h₁ i j (congrArg Fin.val h)
  let s : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨s, ?_⟩
  apply List.ext_getElem
  · simp [permEncoding, hlen]
  · intro i hi hi'
    have h : i < n := by simpa [permEncoding] using hi
    simp only [permEncoding,List.getElem_ofFn,s,Equiv.ofBijective_apply,f]
    exact List.getD_eq_getElem _ _ hi'

set_option maxHeartbeats 400000 in
lemma zval_rawDet (n : ℕ) (A : RawMatrix) : zval (rawDet n A) = (evalRaw n A).det := by
  classical
  let e : Equiv.Perm (Fin n) ↪ List ℕ := ⟨permEncoding,permEncoding_injective⟩
  have hfin : (rawPermList n).toFinset = (Finset.univ : Finset (Equiv.Perm (Fin n))).map e := by
    ext l
    simp only [List.mem_toFinset, Finset.mem_map, Finset.mem_univ, true_and, e]
    exact ⟨exists_permEncoding_of_mem_rawPermList, fun ⟨s,hs⟩ =>
      hs ▸ permEncoding_mem_rawPermList s⟩
  have hnodup : (rawPermList n).Nodup := (nodup_enumRaw n n).filter _
  rw [rawDet, rawDetFromPerms, zval_sum, List.map_map, ← List.sum_toFinset _ hnodup,
    hfin, Finset.sum_map, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro s _
  exact zval_rawTerm A s


end OMA.S_mo_401778

namespace OMA.S_mo_401778

open Matrix Polynomial
open scoped BigOperators

set_option maxHeartbeats 400000 in
private lemma pow_eq_zero_of_gap {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) :
    ∀ k (i j : Fin n), j.val < i.val+k → (A^k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h => by subst j; simp at hij
    simp [Matrix.one_apply, hne]
  | succ k IH =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t.val < i.val+k
    · rw [IH i t ht, zero_mul]
    · have h : j ≤ t := by change j.val ≤ t.val; omega
      rw [hA t j h, mul_zero]

set_option maxHeartbeats 400000 in
private lemma coeff_bound {n : ℕ} (hn : 0 < n) (A : Mat n ℕ) (hA : Ordered A) :
    ∀ i j : Fin n, ((A i j : ℤ)^2 ≤ (n : ℤ) - (polynomial A).coeff (n-1)) := by
  let φ : Mat n ℕ →+* Mat n ℤ := (Nat.castRingHom ℤ).mapMatrix
  have hφ (B : Mat n ℕ) : φ B = integral B := rfl
  have hcart : integral (cartan A) = ∑ k ∈ Finset.range (n+1), (φ A)^k := by
    simp [cartan, ← hφ, map_sum, map_pow]
  have hnil : (φ A)^(n+1) = 0 := by
    rw [← map_pow, ← map_zero φ]
    congr 1
    ext i j
    exact pow_eq_zero_of_gap hA _ _ _ (by omega)
  have hinv : (integral (cartan A))⁻¹ = (1-φ A) := by
    apply Matrix.inv_eq_left_inv
    rw [hcart]
    have h := mul_geom_sum (φ A) (n+1)
    rw [hnil, zero_sub, ← neg_sub (1 : Mat n ℤ) (φ A), neg_mul] at h
    exact neg_injective h
  have hdiag (i : Fin n) : cartan A i i = 1 := by
    unfold cartan
    rw [Matrix.sum_apply, Finset.sum_eq_single 0]
    · simp
    · intro b mb hb
      exact pow_eq_zero_of_gap hA _ _ _ (by omega)
    · simp
  have htrace : trace (integral (cartan A)) = (n : ℤ) := by
    simp [trace, integral, hdiag]
  have hcoeff : (polynomial A).coeff (n-1) =
      n - trace (φ A * (integral (cartan A))ᵀ) := by
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have h := trace_eq_neg_charpoly_coeff (coxeter A)
    change trace (coxeter A) = -(polynomial A).coeff (Fintype.card (Fin n)-1) at h
    simp only [coxeter, Fintype.card_fin, hinv, trace_neg, neg_inj,
      sub_mul, one_mul, trace_sub, trace_transpose, htrace] at h
    exact h.symm
  intro i j
  have hterm (a b : Fin n) : 0 ≤ φ A a b * (integral (cartan A)) a b := by
    simp only [hφ, integral, Matrix.map_apply]
    positivity
  have hsingle : φ A i j * (integral (cartan A)) i j ≤
      trace (φ A * (integral (cartan A))ᵀ) := by
    simp only [trace, mul_apply, transpose_apply]
    calc
      _ ≤ ∑ b : Fin n, φ A i b * (integral (cartan A)) i b :=
        Finset.single_le_sum (fun b _ => hterm i b) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (fun a _ =>
        Finset.sum_nonneg (fun b _ => hterm a b)) (Finset.mem_univ i)
  have hle : A i j ≤ cartan A i j := by
    rw [cartan, Matrix.sum_apply]
    have h := Finset.single_le_sum
      (f := fun k : ℕ => (A^k) i j) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Finset.range (n+1) by simp; omega)
    simpa using h
  have hmul : (A i j : ℤ)^2 ≤ φ A i j * (integral (cartan A)) i j := by
    simp only [hφ, integral, Matrix.map_apply, pow_two]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
  rw [hcoeff]
  linarith

set_option maxHeartbeats 400000 in
lemma finite_realizations (p : ℤ[X]) : Set.Finite {A | realizes p A} := by
  let n := p.natDegree
  let B := ((n : ℤ) - p.coeff (n-1)).natAbs + 1
  let f (A : Mat n (Fin B)) : Mat n ℕ := A.map Fin.val
  apply (Set.finite_range f).subset
  intro A hA
  have H := coeff_bound hA.2.1.1 A hA.1
  rw [hA.2.2] at H
  have bound (i j : Fin n) : A i j < B := by
    have h := H i j
    change (A i j : ℤ)^2 ≤ (n : ℤ) - p.coeff (n-1) at h
    have h0 : (0 : ℤ) ≤ A i j := by positivity
    have h1 : (A i j : ℤ) ≤ (A i j : ℤ)^2 := by
      rcases Nat.eq_zero_or_pos (A i j) with hz | hp
      · simp [hz]
      · have : (1 : ℤ) ≤ A i j := by exact_mod_cast hp
        nlinarith
    have hnonneg : 0 ≤ (n : ℤ) - p.coeff (n-1) := by nlinarith
    have habs := Int.natAbs_of_nonneg hnonneg
    have hh : (A i j : ℤ) ≤ (((n : ℤ) - p.coeff (n-1)).natAbs : ℕ) := by
      rw [habs]
      exact h1.trans h
    exact Nat.lt_succ_of_le (by exact_mod_cast hh)
  exact ⟨fun i j => ⟨A i j, bound i j⟩, rfl⟩


noncomputable section

set_option maxHeartbeats 400000 in
def cap (n : ℕ) (p : ℤ[X]) : ℕ :=
  ((n : ℤ) - p.coeff (n-1)).natAbs + 1

set_option maxHeartbeats 400000 in
abbrev BMat (n b : ℕ) := Mat n (Fin b)

set_option maxHeartbeats 400000 in
def forget {n b : ℕ} (A : BMat n b) : Mat n ℕ := A.map Fin.val

set_option maxHeartbeats 400000 in
lemma below_cap {p : ℤ[X]} {A : Mat p.natDegree ℕ} (hA : realizes p A)
    (i j : Fin p.natDegree) : A i j < cap p.natDegree p := by
  have h := coeff_bound hA.2.1.1 A hA.1 i j
  rw [hA.2.2] at h
  have h1 : (A i j : ℤ) ≤ (A i j : ℤ)^2 := by
    rcases Nat.eq_zero_or_pos (A i j) with hz | hp
    · simp [hz]
    · have : (1 : ℤ) ≤ A i j := by exact_mod_cast hp
      nlinarith
  have hnonneg : 0 ≤ (p.natDegree : ℤ) - p.coeff (p.natDegree-1) := by
    have : (0 : ℤ) ≤ (A i j : ℤ)^2 := sq_nonneg _
    omega
  have hh : (A i j : ℤ) ≤ (((p.natDegree : ℤ) - p.coeff (p.natDegree-1)).natAbs : ℕ) := by
    rw [Int.natAbs_of_nonneg hnonneg]
    exact h1.trans h
  exact Nat.lt_succ_of_le (by exact_mod_cast hh)

set_option maxHeartbeats 400000 in
def move {n : ℕ} (U V : Mat n ℕ) : Prop :=
    (∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j)) ∨
    (∃ v, ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
      ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j)

set_option maxHeartbeats 400000 in
instance {n : ℕ} : DecidableRel (@move n) :=
  fun U V => Classical.propDecidable (move U V)

set_option maxHeartbeats 400000 in
instance {n : ℕ} (A : Mat n ℕ) : Decidable (Ordered A) := Classical.propDecidable _

set_option maxHeartbeats 400000 in
instance {n : ℕ} (A : Mat n ℕ) : Decidable (Connected A) := Classical.propDecidable _

set_option maxHeartbeats 400000 in
private lemma move_bound {n b : ℕ} {U V : Mat n ℕ} (h : move U V)
    (hU : ∀ i j, U i j < b) (i j : Fin n) : V i j < b := by
  rcases h with ⟨s,hs⟩ | ⟨v,_,hv⟩
  · rw [hs]; exact hU _ _
  · rw [hv]; split <;> apply hU

set_option maxHeartbeats 400000 in
private lemma path_bound {n b : ℕ} {U V : Mat n ℕ} (h : Relation.ReflTransGen move U V)
    (hU : ∀ i j, U i j < b) : ∀ i j, V i j < b := by
  induction h with
  | refl => exact hU
  | tail _ h ih => exact move_bound h ih

set_option maxHeartbeats 400000 in
private def liftMat {n b : ℕ} (A : Mat n ℕ) (h : ∀ i j, A i j < b) : BMat n b :=
  fun i j => ⟨A i j, h i j⟩

set_option maxHeartbeats 400000 in
private lemma forget_lift {n b : ℕ} (A : Mat n ℕ) (h : ∀ i j, A i j < b) :
    forget (liftMat A h) = A := rfl

set_option maxHeartbeats 400000 in
private lemma lift_forget {n b : ℕ} (A : BMat n b) :
    liftMat (forget A) (fun i j => (A i j).isLt) = A := by
  ext i j
  rfl

set_option maxHeartbeats 400000 in
def bmove {n b : ℕ} (U V : BMat n b) : Prop := move (forget U) (forget V)

set_option maxHeartbeats 400000 in
instance {n b : ℕ} : DecidableRel (@bmove n b) :=
  fun U V => by unfold bmove; infer_instance

set_option maxHeartbeats 400000 in
private lemma lift_path {n b : ℕ} {A B : Mat n ℕ}
    (h : Relation.ReflTransGen move A B) (hA : ∀ i j, A i j < b)
    (hB : ∀ i j, B i j < b) : Relation.ReflTransGen bmove (liftMat A hA) (liftMat B hB) := by
  induction h with
  | refl => exact .refl
  | @tail U V hU hV ih =>
    exact .tail (ih (path_bound hU hA)) hV

set_option maxHeartbeats 400000 in
lemma bounded_path_iff {n b : ℕ} (A B : BMat n b) :
    Relation.ReflTransGen bmove A B ↔ sameClass (forget A) (forget B) := by
  constructor
  · intro h
    change Relation.ReflTransGen move _ _
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih h
  · intro h
    simpa only [lift_forget] using
      lift_path h (fun i j => (A i j).isLt) (fun i j => (B i j).isLt)

section finiteGraph

variable {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]

set_option maxHeartbeats 400000 in
def expand (s : Finset α) : Finset α :=
  Finset.univ.filter fun x => x ∈ s ∨ ∃ y ∈ s, r y x

set_option maxHeartbeats 400000 in
def reachN (a : α) : ℕ → Finset α
  | 0 => {a}
  | k+1 => expand r (reachN a k)

set_option maxHeartbeats 400000 in
private lemma mem_expand (s : Finset α) (x : α) :
    x ∈ expand r s ↔ x ∈ s ∨ ∃ y ∈ s, r y x := by simp [expand]

set_option maxHeartbeats 400000 in
private lemma reachN_mono (a : α) (k : ℕ) :
    reachN r a k ⊆ reachN r a (k+1) :=
  fun x hx => (mem_expand r _ x).2 (Or.inl hx)

set_option maxHeartbeats 400000 in
private lemma reach_mem_trans (a x : α) (k : ℕ) (h : x ∈ reachN r a k) :
    Relation.ReflTransGen r a x := by
  induction k generalizing x with
  | zero =>
    have hx : x = a := by simpa [reachN] using h
    subst x
    exact .refl
  | succ k ih =>
    rcases (mem_expand r (reachN r a k) x).1 h with hx | ⟨y,hy,h⟩
    · exact ih x hx
    · exact .tail (ih y hy) h

set_option maxHeartbeats 400000 in
private lemma reachN_stable (a : α) (k : ℕ)
    (h : reachN r a k = reachN r a (k+1)) (d : ℕ) :
    reachN r a (k+d) = reachN r a k := by
  induction d with
  | zero => simp
  | succ d ih =>
    change expand r (reachN r a (k+d)) = reachN r a k
    rw [ih]
    exact h.symm

set_option maxHeartbeats 400000 in
private lemma reachN_stable_card (a : α) :
    reachN r a (Fintype.card α) = reachN r a (Fintype.card α + 1) := by
  by_contra h
  have strict (k : ℕ) (hk : k ≤ Fintype.card α) :
      reachN r a k ⊂ reachN r a (k+1) := by
    apply Finset.ssubset_iff_subset_ne.mpr ⟨reachN_mono r a k, ?_⟩
    intro he
    apply h
    rw [show Fintype.card α = k + (Fintype.card α - k) by omega,
      reachN_stable r a k he]
    exact (reachN_stable r a k he (Fintype.card α - k + 1)).symm
  have cards (k : ℕ) (hk : k ≤ Fintype.card α + 1) : k+1 ≤ (reachN r a k).card := by
    induction k with
    | zero => simp [reachN]
    | succ k ih =>
      have hs := Finset.card_lt_card (strict k (by omega))
      have hi := ih (by omega)
      omega
  have hc := cards (Fintype.card α + 1) le_rfl
  have hb := Finset.card_le_univ (reachN r a (Fintype.card α + 1))
  omega

set_option maxHeartbeats 400000 in
lemma mem_reachN_card (a x : α) :
    x ∈ reachN r a (Fintype.card α) ↔ Relation.ReflTransGen r a x := by
  refine ⟨reach_mem_trans r a x _, fun h => ?_⟩
  have hstab := reachN_stable_card r a
  induction h with
  | refl =>
    have hr (k : ℕ) : a ∈ reachN r a k := by
      induction k with
      | zero => simp [reachN]
      | succ k ih => exact reachN_mono r a k ih
    exact hr _
  | @tail y z _ hyz ih =>
    rw [hstab]
    exact (mem_expand r _ z).2 (Or.inr ⟨y,ih,hyz⟩)

end finiteGraph

set_option maxHeartbeats 400000 in
def polyAlg {n : ℕ} (A : Mat n ℕ) : ℤ[X] :=
  (-((1-integral A) * (integral (cartan A))ᵀ)).charpoly

set_option maxHeartbeats 400000 in
lemma polyAlg_eq {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) : polyAlg A = polynomial A := by
  let φ : Mat n ℕ →+* Mat n ℤ := (Nat.castRingHom ℤ).mapMatrix
  have hφ (B : Mat n ℕ) : φ B = integral B := rfl
  have hcart : integral (cartan A) = ∑ k ∈ Finset.range (n+1), (φ A)^k := by
    simp [cartan, ← hφ, map_sum, map_pow]
  have hnil : (φ A)^(n+1) = 0 := by
    rw [← map_pow, ← map_zero φ]
    congr 1
    ext i j
    exact pow_eq_zero_of_gap hA _ _ _ (by omega)
  have hinv : (integral (cartan A))⁻¹ = (1-φ A) := by
    apply Matrix.inv_eq_left_inv
    rw [hcart]
    have h := mul_geom_sum (φ A) (n+1)
    rw [hnil, zero_sub, ← neg_sub (1 : Mat n ℤ) (φ A), neg_mul] at h
    exact neg_injective h
  unfold polyAlg polynomial coxeter
  rw [hinv, hφ]

set_option maxHeartbeats 400000 in
def checkReal {n : ℕ} (p : ℤ[X]) (A : Mat n ℕ) : Prop :=
  Ordered A ∧ Connected A ∧ polyAlg A = p

set_option maxHeartbeats 400000 in
instance {n : ℕ} (p : ℤ[X]) (A : Mat n ℕ) : Decidable (checkReal p A) := by
  unfold checkReal
  infer_instance

set_option maxHeartbeats 400000 in
private lemma check_real_iff {p : ℤ[X]} (A : Mat p.natDegree ℕ) :
    checkReal p A ↔ realizes p A := by
  unfold checkReal realizes
  constructor <;> rintro ⟨h₁,h₂,h₃⟩
  · exact ⟨h₁,h₂,(polyAlg_eq h₁).symm.trans h₃⟩
  · exact ⟨h₁,h₂,(polyAlg_eq h₁).trans h₃⟩


set_option maxHeartbeats 400000 in
def decodeCoeff (x : ℕ × Bool) : ℤ := if x.2 then -(x.1 : ℤ) else x.1

set_option maxHeartbeats 400000 in
private lemma decodeCoeff_encode (x : ℤ) :
    decodeCoeff (x.natAbs, decide (x < 0)) = x := by
  cases x with
  | ofNat a => simp [decodeCoeff]
  | negSucc a =>
    have h : Int.negSucc a < 0 := by omega
    simp only [decodeCoeff, h, decide_true, if_true]
    rfl

set_option maxHeartbeats 400000 in
def inputPolynomial (L : List (ℕ × Bool)) : ℤ[X] :=
  Polynomial.ofFn L.length fun i => decodeCoeff (L[i.val]'i.isLt)

set_option maxHeartbeats 400000 in
private lemma coefficientData_length (p : ℤ[X]) :
    (coefficientData p).length = p.natDegree+1 := by simp [coefficientData]

set_option maxHeartbeats 400000 in
lemma decode_input (p : ℤ[X]) : inputPolynomial (coefficientData p) = p := by
  ext i
  by_cases h : i < (coefficientData p).length
  · rw [inputPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ h]
    simp only [coefficientData, List.getElem_map, List.getElem_range]
    exact decodeCoeff_encode _
  · push Not at h
    rw [inputPolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ h, Polynomial.coeff_eq_zero_of_natDegree_lt]
    rw [coefficientData_length] at h
    omega

set_option maxHeartbeats 400000 in
def enumFn {α : Type} : (n : ℕ) → List α → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n+1, L => L.flatMap (fun a => (enumFn n L).map (Fin.cons a))

set_option maxHeartbeats 400000 in
private lemma mem_enumFn {α : Type} (L : List α) (n : ℕ) (f : Fin n → α)
    (h : ∀ i, f i ∈ L) : f ∈ enumFn n L := by
  induction n with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact i.elim0
  | succ n ih =>
    apply List.mem_flatMap.mpr
    exact ⟨f 0, h 0, List.mem_map.mpr ⟨Fin.tail f, ih _ (fun i => h i.succ), Fin.cons_self_tail _⟩⟩

set_option maxHeartbeats 400000 in
def enumMat (n b : ℕ) : List (BMat n b) :=
  enumFn n (enumFn n (List.finRange b))

set_option maxHeartbeats 400000 in
private lemma mem_enumMat {n b : ℕ} (A : BMat n b) : A ∈ enumMat n b := by
  apply mem_enumFn
  intro i
  apply mem_enumFn
  simp

set_option maxHeartbeats 400000 in
def findFor (n : ℕ) (p : ℤ[X]) : Option (BMat n (cap n p)) :=
  (enumMat n (cap n p)).find? fun A => decide (checkReal p (forget A))

set_option maxHeartbeats 400000 in
def buildFor (n : ℕ) (p : ℤ[X]) : List ℕ :=
  (findFor n p).elim [] fun A => entries (forget A)

set_option maxHeartbeats 400000 in
def classifyFor (n : ℕ) (p : ℤ[X]) : Bool :=
  decide (∀ A B : BMat n (cap n p), checkReal p (forget A) → checkReal p (forget B) →
    B ∈ reachN bmove A (Fintype.card (BMat n (cap n p))))

set_option maxHeartbeats 400000 in
def buildAlg (d : List (ℕ × Bool)) : List ℕ :=
  buildFor (d.length-1) (inputPolynomial d)

set_option maxHeartbeats 400000 in
def classifyAlg (d : List (ℕ × Bool)) : Bool :=
  classifyFor (d.length-1) (inputPolynomial d)

set_option maxHeartbeats 400000 in
lemma buildAlg_correct (p : ℤ[X]) (h : ∃ A, realizes p A) :
    ∃ A, realizes p A ∧ entries A = buildAlg (coefficientData p) := by
  rw [buildAlg, decode_input, coefficientData_length, Nat.add_sub_cancel]
  obtain ⟨A,hA⟩ := h
  have hex : (findFor p.natDegree p).isSome := by
    rw [findFor, List.find?_isSome]
    refine ⟨liftMat A (below_cap hA), mem_enumMat _, ?_⟩
    rw [forget_lift, decide_eq_true_eq]
    exact (check_real_iff A).2 hA
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hex
  have huCheck : (enumMat p.natDegree (cap p.natDegree p)).find?
      (fun V => decide (checkReal p (forget V))) = some U := hU
  have huBool := List.find?_some
    (p := fun V : BMat p.natDegree (cap p.natDegree p) => decide (checkReal p (forget V)))
    huCheck
  have hU' : checkReal p (forget U) := of_decide_eq_true huBool
  exact ⟨forget U, (check_real_iff _).1 hU', by simp [buildFor, hU]⟩

set_option maxHeartbeats 400000 in
lemma classifyAlg_correct (p : ℤ[X]) :
    (classifyAlg (coefficientData p) = true ↔
      ∀ A B, realizes p A → realizes p B → sameClass A B) := by
  rw [classifyAlg, decode_input, coefficientData_length, Nat.add_sub_cancel]
  simp only [classifyFor, decide_eq_true_eq, mem_reachN_card, check_real_iff, bounded_path_iff]
  constructor
  · intro h A B hA hB
    simpa only [forget_lift] using
      h (liftMat A (below_cap hA)) (liftMat B (below_cap hB))
        (by rwa [forget_lift]) (by rwa [forget_lift])
  · intro h A B hA hB
    exact h _ _ hA hB

end

end OMA.S_mo_401778


namespace OMA.S_mo_401778

open Matrix Polynomial

set_option maxHeartbeats 400000 in
abbrev NatRows := List (List ℕ)

set_option maxHeartbeats 400000 in
def decodeRows (n : ℕ) (L : NatRows) : Mat n ℕ :=
  fun i j => (L.getD i.val []).getD j.val 0

set_option maxHeartbeats 400000 in
def encodeRows {n : ℕ} (A : Mat n ℕ) : NatRows :=
  List.ofFn fun i => List.ofFn (A i)

set_option maxHeartbeats 400000 in
def enumCards {α : Type} (L : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => L.flatMap fun x => (enumCards L n).map (List.cons x)

set_option maxHeartbeats 400000 in
lemma primrec_enumCards {α : Type} [Primcodable α] : Primrec₂ (@enumCards α) := by
  have hmap : Primrec₂ (fun q : List α × (ℕ × List (List α)) => fun x : α =>
      q.2.2.map (List.cons x)) := by
    apply Primrec₂.mk
    exact Primrec.list_map
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  have hstep : Primrec₂ (fun L : List α => fun t : ℕ × List (List α) =>
      L.flatMap (fun x => t.2.map (List.cons x))) :=
    (Primrec.list_flatMap Primrec.fst hmap).to₂
  refine (Primrec.nat_rec (Primrec.const [[]]) hstep).of_eq fun L n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [enumCards, ih]

set_option maxHeartbeats 400000 in
def enumRows (n b : ℕ) : List NatRows := enumCards (enumRaw b n) n

set_option maxHeartbeats 400000 in
lemma primrec_enumRows : Primrec₂ enumRows :=
  primrec_enumCards.comp (primrec_enumRaw.comp Primrec.snd Primrec.fst) Primrec.fst

set_option maxHeartbeats 400000 in
private lemma mem_enumCards {α : Type} (xs : List α) (n : ℕ) (L : List α) :
    L ∈ enumCards xs n ↔ L.length = n ∧ ∀ x ∈ L, x ∈ xs := by
  induction n generalizing L with
  | zero => cases L <;> simp [enumCards]
  | succ n ih =>
    cases L with
    | nil => simp [enumCards]
    | cons a L =>
      simp only [enumCards, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨x,hx,L',hL',hxa,hLL⟩
        subst x
        subst L'
        obtain ⟨hlen,hall⟩ := (ih L).mp hL'
        exact ⟨hlen,hx,hall⟩
      · rintro ⟨hlen,ha,hall⟩
        exact ⟨a,ha,L,(ih L).mpr ⟨hlen,hall⟩,rfl,rfl⟩

set_option maxHeartbeats 400000 in
private lemma enumRaw_eq_enumCards (b n : ℕ) :
    enumRaw b n = enumCards (List.range b) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [enumRaw,enumCards,ih]

set_option maxHeartbeats 400000 in
lemma mem_enumRows (n b : ℕ) (L : NatRows) :
    L ∈ enumRows n b ↔
      L.length = n ∧ ∀ row ∈ L, row.length = n ∧ ∀ x ∈ row, x < b := by
  simp [enumRows, mem_enumCards, enumRaw_eq_enumCards]

set_option maxHeartbeats 400000 in
lemma decode_encodeRows {n : ℕ} (A : Mat n ℕ) :
    decodeRows n (encodeRows A) = A := by
  ext i j
  have hi : i.val < (encodeRows A).length := by simpa [encodeRows] using i.isLt
  unfold decodeRows
  rw [List.getD_eq_getElem _ _ hi]
  simp only [encodeRows,List.getElem_ofFn]
  have hj : j.val < (List.ofFn (A i)).length := by simpa using j.isLt
  rw [List.getD_eq_getElem _ _ hj]
  simp

set_option maxHeartbeats 400000 in
lemma encode_decodeRows {n b : ℕ} {L : NatRows} (h : L ∈ enumRows n b) :
    encodeRows (decodeRows n L) = L := by
  obtain ⟨hlen,hrow⟩ := (mem_enumRows _ _ _).mp h
  apply List.ext_getElem
  · simp [encodeRows,hlen]
  · intro i hi hL
    have iN : i < n := by simpa [encodeRows] using hi
    simp only [encodeRows,List.getElem_ofFn]
    have hrlen : L[i].length = n := (hrow _ (List.getElem_mem hL)).1
    apply List.ext_getElem
    · simp [hrlen]
    · intro j h₁ h₂
      simp only [List.getElem_ofFn,decodeRows]
      change (L.getD i []).getD j 0 = L[i][j]
      rw [List.getD_eq_getElem _ _ hL,List.getD_eq_getElem _ _ h₂]

set_option maxHeartbeats 400000 in
lemma encodeRows_mem {n b : ℕ} (A : Mat n ℕ) (h : ∀ i j, A i j < b) :
    encodeRows A ∈ enumRows n b := by
  apply (mem_enumRows _ _ _).mpr
  constructor
  · simp [encodeRows]
  · intro row hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    constructor
    · simp
    · intro x hx
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact h i j

set_option maxHeartbeats 400000 in
private lemma rawBound_signed (n : ℕ) (x : ℤ) :
    (bif decide (x < 0) then n+x.natAbs else (n-x.natAbs)+(x.natAbs-n)) + 1 =
      ((n : ℤ)-x).natAbs+1 := by
  by_cases h : x < 0
  · have hh : ((n + x.natAbs : ℕ) : ℤ) = (n : ℤ)-x := by
      simp [Int.ofNat_natAbs_of_nonpos h.le, sub_eq_add_neg]
    simp only [h,decide_true,Bool.cond_true]
    rw [← hh,Int.natAbs_natCast]
  · have hh : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (le_of_not_gt h)
    simp only [h,decide_false,Bool.cond_false]
    rw [← hh,Int.natAbs_natCast]
    by_cases h' : x.natAbs ≤ n
    · rw [Int.natAbs_natCast_sub_natCast_of_ge h',Nat.sub_eq_zero_of_le h',add_zero]
    · have h'' : n ≤ x.natAbs := le_of_not_ge h'
      rw [Int.natAbs_natCast_sub_natCast_of_le h'',Nat.sub_eq_zero_of_le h'',zero_add]

set_option maxHeartbeats 400000 in
lemma rawBound_coefficientData (p : ℤ[X]) :
    rawBound (coefficientData p) = cap p.natDegree p := by
  have hlen : (coefficientData p).length = p.natDegree+1 := by simp [coefficientData]
  simp only [rawBound,hlen,Nat.add_sub_cancel]
  have hi : p.natDegree - 1 < (coefficientData p).length := by rw [hlen]; omega
  rw [List.getD_eq_getElem _ _ hi]
  simp only [coefficientData,List.getElem_map,List.getElem_range,cap]
  exact rawBound_signed _ _

set_option maxHeartbeats 400000 in
def buildFromRows (test : List (ℕ × Bool) → NatRows → Bool) (d : List (ℕ × Bool)) : List ℕ :=
  (((enumRows (d.length-1) (rawBound d)).find? (test d)).getD []).flatten

set_option maxHeartbeats 400000 in
lemma primrec_buildFromRows {test : List (ℕ × Bool) → NatRows → Bool}
    (ht : Primrec₂ test) : Primrec (buildFromRows test) := by
  have hn : Primrec (fun d : List (ℕ × Bool) => d.length-1) :=
    Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)
  have he : Primrec (fun d : List (ℕ × Bool) => enumRows (d.length-1) (rawBound d)) :=
    primrec_enumRows.comp hn primrec_rawBound
  exact Primrec.list_flatten.comp
    (Primrec.option_getD.comp (primrec_find he ht) (Primrec.const []))

set_option maxHeartbeats 400000 in
lemma exactBuildOfCertifiedRowTest (test : List (ℕ × Bool) → NatRows → Bool)
    (ht : Primrec₂ test)
    (htest : ∀ p L, test (coefficientData p) L = true ↔ realizes p (decodeRows p.natDegree L)) :
    ∃ build : List (ℕ × Bool) → List ℕ, Computable build ∧
      ∀ p : ℤ[X], (∃ A, realizes p A) →
        ∃ A, realizes p A ∧ entries A = build (coefficientData p) := by
  refine ⟨buildFromRows test, (primrec_buildFromRows ht).to_comp, ?_⟩
  intro p hex
  obtain ⟨A,hA⟩ := hex
  have hlen : (coefficientData p).length = p.natDegree+1 := by simp [coefficientData]
  rw [buildFromRows, hlen, Nat.add_sub_cancel, rawBound_coefficientData]
  let L := enumRows p.natDegree (cap p.natDegree p)
  let q := test (coefficientData p)
  have hfind : (L.find? q).isSome := by
    rw [List.find?_isSome]
    refine ⟨encodeRows A, encodeRows_mem A (below_cap hA), ?_⟩
    rw [show q (encodeRows A) = test (coefficientData p) (encodeRows A) from rfl, htest,
      decode_encodeRows]
    exact hA
  obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp hfind
  have hb : B ∈ L := List.mem_of_find?_eq_some hB
  have hbtest := List.find?_some (p:=q) hB
  refine ⟨decodeRows p.natDegree B,(htest p B).mp hbtest,?_⟩
  change (encodeRows (decodeRows p.natDegree B)).flatten = ((L.find? q).getD []).flatten
  rw [encode_decodeRows hb,hB]
  rfl

end OMA.S_mo_401778


namespace OMA.S_mo_401778

set_option maxHeartbeats 400000 in
abbrev Rows := List (List ℕ)

set_option maxHeartbeats 400000 in
def entryRaw (A : Rows) (i j : ℕ) : ℕ := (A.getD i []).getD j 0

set_option maxHeartbeats 400000 in
def decodeRaw (n : ℕ) (A : Rows) : Mat n ℕ := fun i j => entryRaw A i.val j.val

set_option maxHeartbeats 400000 in
lemma primrec_entryRaw : Primrec (fun q : Rows × ℕ × ℕ => entryRaw q.1 q.2.1 q.2.2) :=
  (Primrec.list_getD 0).comp
    ((Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

set_option maxHeartbeats 400000 in
private def scan1 (n : ℕ) (f : ℕ → Bool) := (List.range n).any f

set_option maxHeartbeats 400000 in
private def scan2 (n : ℕ) (f : ℕ → ℕ → Bool) := scan1 n fun i => scan1 n (f i)

set_option maxHeartbeats 400000 in
private lemma scan1_true {n : ℕ} {f : ℕ → Bool} :
    scan1 n f = true ↔ ∃ i : Fin n, f i.val = true := by
  simp only [scan1,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,hi⟩,h⟩
  · rintro ⟨i,h⟩
    exact ⟨i.val,i.isLt,h⟩

set_option maxHeartbeats 400000 in
private lemma scan2_true {n : ℕ} {f : ℕ → ℕ → Bool} :
    scan2 n f = true ↔ ∃ i j : Fin n, f i.val j.val = true := by
  simp only [scan2,scan1_true]

set_option maxHeartbeats 400000 in
private lemma primrec_scan1 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → Bool}
    (hn : Primrec n) (hf : Primrec₂ f) : Primrec (fun a => scan1 (n a) (f a)) :=
  primrec_any (Primrec.list_range.comp hn) hf

set_option maxHeartbeats 400000 in
private lemma primrec_scan2 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ → Bool}
    (hn : Primrec n) (hf : Primrec (fun q : α × ℕ × ℕ => f q.1 q.2.1 q.2.2)) :
    Primrec (fun a => scan2 (n a) (f a)) := by
  apply primrec_scan1 hn
  apply Primrec₂.mk
  apply primrec_scan1 (hn.comp Primrec.fst)
  apply Primrec₂.mk
  exact hf.comp
    ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

set_option maxHeartbeats 400000 in
private def badOrder (A : Rows) (i j : ℕ) : Bool :=
  decide (j ≤ i) && !(entryRaw A i j == 0)

set_option maxHeartbeats 400000 in
def rawOrdered (n : ℕ) (A : Rows) : Bool := !(scan2 n (badOrder A))

set_option maxHeartbeats 400000 in
lemma primrec_rawOrdered : Primrec₂ rawOrdered := by
  apply Primrec₂.mk
  apply Primrec.not.comp
  apply primrec_scan2 Primrec.fst
  exact Primrec.and.comp
    (Primrec.nat_le.decide.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
    (Primrec.not.comp (Primrec.beq.comp (primrec_entryRaw.comp
       ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)) (Primrec.const 0)))

set_option maxHeartbeats 400000 in
lemma rawOrdered_correct (n : ℕ) (A : Rows) :
    rawOrdered n A = true ↔ Ordered (decodeRaw n A) := by
  simp only [rawOrdered, Bool.not_eq_true_eq_eq_false, ← Bool.not_eq_true, scan2_true,
    badOrder, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h i j hij
    by_contra hn
    exact h ⟨i,j,hij,hn⟩
  · rintro h ⟨i,j,hij,hne⟩
    exact hne (h i j hij)

set_option maxHeartbeats 400000 in
def cutBit (C : List ℕ) (i : ℕ) : Bool := !(C.getD i 0 == 0)

set_option maxHeartbeats 400000 in
private lemma primrec_cutBit : Primrec₂ cutBit := by
  apply Primrec₂.mk
  exact Primrec.not.comp (Primrec.beq.comp ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd)
    (Primrec.const 0))

set_option maxHeartbeats 400000 in
private def cutSet (n : ℕ) (C : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => cutBit C i.val)

set_option maxHeartbeats 400000 in
private lemma mem_cutSet {n : ℕ} {C : List ℕ} {i : Fin n} :
    i ∈ cutSet n C ↔ cutBit C i.val = true := by simp [cutSet]

set_option maxHeartbeats 400000 in
private def rawCross (A : Rows) (C : List ℕ) (i j : ℕ) : Bool :=
  (cutBit C i && !(cutBit C j)) && (!(entryRaw A i j == 0) || !(entryRaw A j i == 0))

set_option maxHeartbeats 400000 in
private def badCut (n : ℕ) (A : Rows) (C : List ℕ) : Bool :=
  (scan1 n (cutBit C) && scan1 n (fun j => !(cutBit C j))) && !(scan2 n (rawCross A C))

set_option maxHeartbeats 400000 in
def rawConnected (n : ℕ) (A : Rows) : Bool :=
  decide (0 < n) && !((enumRaw 2 n).any (badCut n A))

set_option maxHeartbeats 400000 in
private lemma primrec_rawCross :
    Primrec (fun q : (Rows × List ℕ) × ℕ × ℕ => rawCross q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hA : Primrec (fun q : (Rows × List ℕ) × ℕ × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
  have hC : Primrec (fun q : (Rows × List ℕ) × ℕ × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun q : (Rows × List ℕ) × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun q : (Rows × List ℕ) × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have he {i j : ((Rows × List ℕ) × ℕ × ℕ) → ℕ} (hi : Primrec i) (hj : Primrec j) :
      Primrec (fun q : (Rows × List ℕ) × ℕ × ℕ => !(entryRaw q.1.1 (i q) (j q) == 0)) :=
    Primrec.not.comp (Primrec.beq.comp (primrec_entryRaw.comp (hA.pair (hi.pair hj)))
      (Primrec.const 0))
  exact Primrec.and.comp
    (Primrec.and.comp (primrec_cutBit.comp hC hi) (Primrec.not.comp (primrec_cutBit.comp hC hj)))
    (Primrec.or.comp (he hi hj) (he hj hi))

set_option maxHeartbeats 400000 in
private lemma primrec_badCut : Primrec₂ (fun (q : ℕ × Rows) C => badCut q.1 q.2 C) := by
  apply Primrec₂.mk
  let Q := (ℕ × Rows) × List ℕ
  have hN : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hC : Primrec (fun q : Q => q.2) := Primrec.snd
  have hinc : Primrec₂ (fun (q : Q) (i : ℕ) => cutBit q.2 i) :=
    primrec_cutBit.comp₂ (hC.comp₂ Primrec₂.left) Primrec₂.right
  have he : Primrec (fun q : Q × ℕ × ℕ => rawCross q.1.1.2 q.1.2 q.2.1 q.2.2) :=
    primrec_rawCross.comp (((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
       (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  exact Primrec.and.comp
    (Primrec.and.comp (primrec_scan1 hN hinc)
       (primrec_scan1 hN (Primrec.not.comp₂ hinc)))
    (Primrec.not.comp (primrec_scan2 hN he))

set_option maxHeartbeats 400000 in
lemma primrec_rawConnected : Primrec₂ rawConnected := by
  apply Primrec₂.mk
  exact Primrec.and.comp
    (Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.fst)
    (Primrec.not.comp (primrec_any (primrec_enumRaw.comp (Primrec.const 2) Primrec.fst)
      primrec_badCut))

set_option maxHeartbeats 400000 in
private lemma crossing_iff {n : ℕ} {A : Rows} {C : List ℕ} :
    scan2 n (rawCross A C) = true ↔
      ∃ i ∈ cutSet n C, ∃ j ∉ cutSet n C, decodeRaw n A i j ≠ 0 ∨ decodeRaw n A j i ≠ 0 := by
  simp only [scan2_true, rawCross, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true_eq_eq_false, ← Bool.not_eq_true, beq_iff_eq, mem_cutSet,decodeRaw]
  constructor
  · rintro ⟨i,j,⟨hi,hj⟩,he⟩
    exact ⟨i,hi,j,hj,he⟩
  · rintro ⟨i,hi,j,hj,he⟩
    exact ⟨i,j,⟨hi,hj⟩,he⟩

set_option maxHeartbeats 400000 in
private lemma cut_nonempty_iff {n : ℕ} {C : List ℕ} :
    scan1 n (cutBit C) = true ↔ (cutSet n C).Nonempty := by
  simp only [scan1_true,Finset.Nonempty,mem_cutSet]

set_option maxHeartbeats 400000 in
private lemma cut_proper_iff {n : ℕ} {C : List ℕ} :
    scan1 n (fun j => !(cutBit C j)) = true ↔ cutSet n C ≠ Finset.univ := by
  simp only [scan1_true,Bool.not_eq_true_eq_eq_false, ← Bool.not_eq_true, ← mem_cutSet]
  constructor
  · rintro ⟨j,hj⟩ he
    exact hj (he ▸ Finset.mem_univ j)
  · intro h
    by_contra hh
    apply h
    ext j
    simp only [Finset.mem_univ,iff_true]
    by_contra hne
    exact hh ⟨j,hne⟩

set_option maxHeartbeats 400000 in
private lemma badCut_correct {n : ℕ} {A : Rows} {C : List ℕ} :
    badCut n A C = true ↔
      ((cutSet n C).Nonempty ∧ cutSet n C ≠ Finset.univ) ∧
        ¬ ∃ i ∈ cutSet n C, ∃ j ∉ cutSet n C, decodeRaw n A i j ≠ 0 ∨ decodeRaw n A j i ≠ 0 := by
  simp only [badCut,Bool.and_eq_true,cut_nonempty_iff,cut_proper_iff,
    Bool.not_eq_true_eq_eq_false,← Bool.not_eq_true,crossing_iff]

set_option maxHeartbeats 400000 in
private lemma mem_enumRaw_of_bounded (b k : ℕ) (L : List ℕ) (hk : L.length = k)
    (hb : ∀ x ∈ L, x < b) : L ∈ enumRaw b k := by
  induction L generalizing k with
  | nil =>
    subst k
    simp [enumRaw]
  | cons x L ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have H : L.length = k := by simpa using hk
      simp only [enumRaw,List.mem_flatMap,List.mem_range,List.mem_map]
      exact ⟨x,hb x (by simp),L,ih k H (fun a ha => hb a (by simp [ha])),rfl⟩

set_option maxHeartbeats 400000 in
private lemma cut_all {n : ℕ} (s : Finset (Fin n)) : ∃ C ∈ enumRaw 2 n, cutSet n C = s := by
  let C := List.ofFn (fun i : Fin n => if i ∈ s then 1 else 0)
  have hm : C ∈ enumRaw 2 n := by
    apply mem_enumRaw_of_bounded
    · simp [C]
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      split <;> decide
  refine ⟨C,hm,?_⟩
  ext i
  rw [mem_cutSet]
  unfold cutBit C
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  by_cases h : i ∈ s <;> simp [h]

set_option maxHeartbeats 400000 in
lemma rawConnected_correct (n : ℕ) (A : Rows) :
    rawConnected n A = true ↔ Connected (decodeRaw n A) := by
  simp only [rawConnected,Connected,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true_eq_eq_false,← Bool.not_eq_true,List.any_eq_true,badCut_correct]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,fun S hne hS => ?_⟩
    by_contra hc
    obtain ⟨C,hC,he⟩ := cut_all S
    exact h ⟨C,hC,by rw [he]; exact ⟨⟨hne,hS⟩,hc⟩⟩
  · rintro ⟨hn,h⟩
    refine ⟨hn,?_⟩
    rintro ⟨C,_,⟨hne,hS⟩,hno⟩
    exact hno (h _ hne hS)

end OMA.S_mo_401778


namespace OMA.S_mo_401778

open Matrix Polynomial

set_option maxHeartbeats 400000 in
/-- Compare an integer-valued determinant evaluator with the signed input
coefficients at each of the first n+1 integer points. -/
def discreteCoxTest (detAt : ℕ × ℕ × NatRows → ZCode)
    (n : ℕ) (A : NatRows) (d : List (ℕ × Bool)) : Bool :=
  !((List.range (n+1)).any fun t =>
    !(zeq (detAt (n,t,A)) (rawInputEval d t)))

set_option maxHeartbeats 400000 in
lemma primrec_discreteCoxTest {detAt : ℕ × ℕ × NatRows → ZCode} (hd : Primrec detAt) :
    Primrec (fun q : ℕ × NatRows × List (ℕ × Bool) => discreteCoxTest detAt q.1 q.2.1 q.2.2) := by
  apply Primrec.not.comp
  apply primrec_any (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
  apply Primrec₂.mk
  let γ := (ℕ × NatRows × List (ℕ × Bool)) × ℕ
  have hn : Primrec (fun q : γ => q.1.1) := Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun q : γ => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun q : γ => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.not.comp (primrec_zeq.comp
    (hd.comp (hn.pair (Primrec.snd.pair ha)))
    (primrec_rawInputEval.comp hs Primrec.snd))

set_option maxHeartbeats 400000 in
lemma discreteCoxTest_correct (detAt : ℕ × ℕ × NatRows → ZCode)
    (hdet : ∀ n t L, zval (detAt (n,t,L)) = (polyAlg (decodeRows n L)).eval (t : ℤ))
    (n : ℕ) (A : NatRows) (p : ℤ[X]) (hp : p.natDegree ≤ n) :
    discreteCoxTest detAt n A (coefficientData p) = true ↔
      polyAlg (decodeRows n A) = p := by
  unfold discreteCoxTest
  rw [Bool.not_eq_true', List.any_eq_false]
  have ht (t : ℕ) : zval (rawInputEval (coefficientData p) t) = p.eval (t : ℤ) :=
    zval_rawInputEval p t
  have eval_iff (t : ℕ) :
      ¬ (!zeq (detAt (n,t,A)) (rawInputEval (coefficientData p) t)) ↔
        (polyAlg (decodeRows n A)).eval (t : ℤ) = p.eval (t : ℤ) := by
    simp [hdet, ht]
  constructor
  · intro heval
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq
      (polyAlg (decodeRows n A)) p (f := fun i : Fin (n+1) => (i.val : ℤ))
    · intro i j hij
      change (i.val : ℤ) = (j.val : ℤ) at hij
      exact Fin.ext (by exact_mod_cast hij)
    · intro i
      exact (eval_iff _).1 (heval _ (List.mem_range.mpr i.isLt))
    · simpa only [polyAlg, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
        max_eq_left hp] using Nat.lt_succ_self n
  · intro he t ht'
    exact (eval_iff _).2 (by rw [he])

set_option maxHeartbeats 400000 in
def rowTestUsing (ord conn : ℕ → NatRows → Bool) (detAt : ℕ × ℕ × NatRows → ZCode)
    (d : List (ℕ × Bool)) (L : NatRows) : Bool :=
  let n := d.length-1
  (ord n L && conn n L) && discreteCoxTest detAt n L d

set_option maxHeartbeats 400000 in
lemma primrec_rowTestUsing {ord conn : ℕ → NatRows → Bool} {detAt : ℕ × ℕ × NatRows → ZCode}
    (ho : Primrec₂ ord) (hc : Primrec₂ conn) (hd : Primrec detAt) :
    Primrec₂ (rowTestUsing ord conn detAt) := by
  apply Primrec₂.mk
  let γ := List (ℕ × Bool) × NatRows
  have hn : Primrec (fun q : γ => q.1.length-1) :=
    Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1)
  have hp : Primrec (fun q : γ => discreteCoxTest detAt (q.1.length-1) q.2 q.1) :=
    (primrec_discreteCoxTest hd).comp (hn.pair (Primrec.snd.pair Primrec.fst))
  exact Primrec.and.comp (Primrec.and.comp (ho.comp hn Primrec.snd) (hc.comp hn Primrec.snd)) hp

set_option maxHeartbeats 400000 in
lemma rowTestUsing_correct (ord conn : ℕ → NatRows → Bool)
    (detAt : ℕ × ℕ × NatRows → ZCode)
    (ho : ∀ n L, ord n L = true ↔ Ordered (decodeRows n L))
    (hc : ∀ n L, conn n L = true ↔ Connected (decodeRows n L))
    (hd : ∀ n t L, zval (detAt (n,t,L)) = (polyAlg (decodeRows n L)).eval (t : ℤ))
    (p : ℤ[X]) (L : NatRows) :
    rowTestUsing ord conn detAt (coefficientData p) L = true ↔ realizes p (decodeRows p.natDegree L) := by
  have hlen : (coefficientData p).length = p.natDegree+1 := by simp [coefficientData]
  simp only [rowTestUsing,hlen,Nat.add_sub_cancel,Bool.and_eq_true,ho,hc,realizes,
    discreteCoxTest_correct detAt hd _ _ _ (le_refl p.natDegree)]
  constructor
  · rintro ⟨⟨ho',hc'⟩,hp⟩
    exact ⟨ho',hc',(polyAlg_eq ho').symm.trans hp⟩
  · rintro ⟨ho',hc',hp⟩
    exact ⟨⟨ho',hc'⟩,(polyAlg_eq ho').trans hp⟩

set_option maxHeartbeats 400000 in
lemma exactBuildFromNumericDet (ord conn : ℕ → NatRows → Bool)
    (detAt : ℕ × ℕ × NatRows → ZCode)
    (hpo : Primrec₂ ord) (hpc : Primrec₂ conn) (hpd : Primrec detAt)
    (ho : ∀ n L, ord n L = true ↔ Ordered (decodeRows n L))
    (hc : ∀ n L, conn n L = true ↔ Connected (decodeRows n L))
    (hd : ∀ n t L, zval (detAt (n,t,L)) = (polyAlg (decodeRows n L)).eval (t : ℤ)) :
    ∃ build : List (ℕ × Bool) → List ℕ, Computable build ∧
      ∀ p : ℤ[X], (∃ A, realizes p A) →
        ∃ A, realizes p A ∧ entries A = build (coefficientData p) :=
  exactBuildOfCertifiedRowTest _ (primrec_rowTestUsing hpo hpc hpd)
    (rowTestUsing_correct ord conn detAt ho hc hd)

end OMA.S_mo_401778


namespace OMA.S_mo_401778

open Matrix Polynomial

set_option maxHeartbeats 400000 in
def classifyFromRows (isReal : List (ℕ × Bool) → NatRows → Bool)
    (isSame : List (ℕ × Bool) → NatRows → NatRows → Bool)
    (d : List (ℕ × Bool)) : Bool :=
  let L := enumRows (d.length-1) (rawBound d)
  !(L.any fun A => L.any fun B => (isReal d A && isReal d B) && !(isSame d A B))

set_option maxHeartbeats 400000 in
lemma primrec_classifyFromRows
    {isReal : List (ℕ × Bool) → NatRows → Bool}
    {isSame : List (ℕ × Bool) → NatRows → NatRows → Bool}
    (hr : Primrec₂ isReal)
    (hs : Primrec (fun q : List (ℕ × Bool) × NatRows × NatRows => isSame q.1 q.2.1 q.2.2)) :
    Primrec (classifyFromRows isReal isSame) := by
  let α := List (ℕ × Bool)
  have hn : Primrec (fun d : α => d.length-1) :=
    Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)
  have hL : Primrec (fun d : α => enumRows (d.length-1) (rawBound d)) :=
    primrec_enumRows.comp hn primrec_rawBound
  apply Primrec.not.comp
  apply primrec_any hL
  apply Primrec₂.mk
  apply primrec_any (hL.comp Primrec.fst)
  apply Primrec₂.mk
  let γ := (α × NatRows) × NatRows
  have hd : Primrec (fun q : γ => q.1.1) := Primrec.fst.comp Primrec.fst
  have hA : Primrec (fun q : γ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hB : Primrec (fun q : γ => q.2) := Primrec.snd
  exact Primrec.and.comp (Primrec.and.comp (hr.comp hd hA) (hr.comp hd hB))
    (Primrec.not.comp (hs.comp (hd.pair (hA.pair hB))))

set_option maxHeartbeats 400000 in
lemma exactClassifyOfCertifiedRowTests
    (isReal : List (ℕ × Bool) → NatRows → Bool)
    (isSame : List (ℕ × Bool) → NatRows → NatRows → Bool)
    (hr : Primrec₂ isReal)
    (hs : Primrec (fun q : List (ℕ × Bool) × NatRows × NatRows => isSame q.1 q.2.1 q.2.2))
    (hReal : ∀ p L, isReal (coefficientData p) L = true ↔ realizes p (decodeRows p.natDegree L))
    (hSame : ∀ p A B, A ∈ enumRows p.natDegree (cap p.natDegree p) →
      B ∈ enumRows p.natDegree (cap p.natDegree p) →
      (isSame (coefficientData p) A B = true ↔
        sameClass (decodeRows p.natDegree A) (decodeRows p.natDegree B))) :
    ∃ classify : List (ℕ × Bool) → Bool, Computable classify ∧
      ∀ p : ℤ[X], (∃ A, realizes p A) →
        (classify (coefficientData p) = true ↔
          ∀ A B, realizes p A → realizes p B → sameClass A B) := by
  refine ⟨classifyFromRows isReal isSame,(primrec_classifyFromRows hr hs).to_comp,?_⟩
  intro p _
  have hlen : (coefficientData p).length = p.natDegree+1 := by simp [coefficientData]
  rw [classifyFromRows, hlen, Nat.add_sub_cancel, rawBound_coefficientData,
    Bool.not_eq_true', List.any_eq_false]
  let L := enumRows p.natDegree (cap p.natDegree p)
  let d := coefficientData p
  have hclaim (A B : NatRows) (hA : A ∈ L) (hB : B ∈ L) :
      ((isReal d A && isReal d B) && !(isSame d A B)) = true ↔
       (realizes p (decodeRows p.natDegree A) ∧ realizes p (decodeRows p.natDegree B)) ∧
         ¬ sameClass (decodeRows p.natDegree A) (decodeRows p.natDegree B) := by
    simp only [Bool.and_eq_true,Bool.not_eq_true']
    rw [hReal p A,hReal p B, ← Bool.not_eq_true, hSame p A B hA hB]
  constructor
  · intro h A B hA hB
    let rA := encodeRows A
    let rB := encodeRows B
    have hrA : rA ∈ L := encodeRows_mem A (below_cap hA)
    have hrB : rB ∈ L := encodeRows_mem B (below_cap hB)
    by_contra hbad
    apply h rA hrA
    apply List.any_eq_true.mpr
    refine ⟨rB,hrB,(hclaim rA rB hrA hrB).mpr ?_⟩
    simpa only [rA,rB,decode_encodeRows] using And.intro (And.intro hA hB) hbad
  · intro h A hA hbad
    obtain ⟨B,hB,hb⟩ := List.any_eq_true.mp hbad
    obtain ⟨⟨ha,hb⟩,hn⟩ := (hclaim A B hA hB).mp hb
    exact hn (h _ _ ha hb)

end OMA.S_mo_401778


namespace OMA.S_mo_401778

set_option maxHeartbeats 400000 in
def rawIter {α : Type} (edge : α → ℕ → ℕ → Bool) (ctx : α) (n k i : ℕ) :=
  (rawExpand edge (ctx,n))^[k] [i]

set_option maxHeartbeats 400000 in
private lemma rawIter_bound {α : Type} (edge : α → ℕ → ℕ → Bool) (ctx : α) (n k : ℕ)
    (i : Fin n) (x : ℕ) (hx : x ∈ rawIter edge ctx n k i.val) : x < n := by
  cases k with
  | zero =>
    have H : x = i.val := by simpa [rawIter] using hx
    exact H ▸ i.isLt
  | succ k =>
    unfold rawIter at hx
    rw [Function.iterate_succ_apply'] at hx
    exact List.mem_range.mp (List.mem_filter.mp hx).1

set_option maxHeartbeats 400000 in
lemma rawIter_correct {α : Type} (edge : α → ℕ → ℕ → Bool) (ctx : α) (n k : ℕ)
    (i j : Fin n) :
    j.val ∈ rawIter edge ctx n k i.val ↔
      j ∈ reachN (fun a b : Fin n => edge ctx a.val b.val = true) i k := by
  induction k generalizing j with
  | zero =>
    simp only [rawIter,Function.iterate_zero,id_eq,List.mem_singleton,reachN,Finset.mem_singleton]
    exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩
  | succ k ih =>
    unfold rawIter
    rw [Function.iterate_succ_apply']
    simp only [rawExpand,List.mem_filter,List.mem_range,j.isLt,true_and,Bool.or_eq_true,
      List.any_eq_true,beq_iff_eq,reachN,expand,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨x,hx,he⟩ | ⟨x,hx,he⟩)
      · subst x
        exact Or.inl ((ih j).mp hx)
      · let a : Fin n := ⟨x,rawIter_bound edge ctx n k i x hx⟩
        exact Or.inr ⟨a,(ih a).mp hx,he⟩
    · rintro (hj | ⟨x,hx,he⟩)
      · exact Or.inl ⟨j.val,(ih j).mpr hj,rfl⟩
      · exact Or.inr ⟨x.val,(ih x).mpr hx,he⟩

set_option maxHeartbeats 400000 in
/-- The numeric bounded-reachability kernel on a finite indexed graph decides exactly
the reflexive-transitive closure of its Boolean edge relation. -/
lemma rawReach_correct {α : Type} (edge : α → ℕ → ℕ → Bool) (ctx : α) (n : ℕ)
    (i j : Fin n) :
    j.val ∈ rawReach edge (ctx,n,i.val) ↔
      Relation.ReflTransGen (fun a b : Fin n => edge ctx a.val b.val = true) i j := by
  change j.val ∈ rawIter edge ctx n n i.val ↔ _
  rw [rawIter_correct]
  simpa only [Fintype.card_fin] using
    (mem_reachN_card (fun a b : Fin n => edge ctx a.val b.val = true) i j)

end OMA.S_mo_401778


namespace OMA.S_mo_401778

local instance : BEq NatRows := instBEqOfDecidableEq

set_option maxHeartbeats 400000 in
def stateEdge (edge : ℕ → NatRows → NatRows → Bool)
    (ctx : ℕ × List NatRows) (i j : ℕ) : Bool :=
  edge ctx.1 (ctx.2.getD i []) (ctx.2.getD j [])

set_option maxHeartbeats 400000 in
lemma primrec_stateEdge {edge : ℕ → NatRows → NatRows → Bool}
    (hp : Primrec (fun q : ℕ × NatRows × NatRows => edge q.1 q.2.1 q.2.2)) :
    Primrec (fun q : (ℕ × List NatRows) × ℕ × ℕ => stateEdge edge q.1 q.2.1 q.2.2) := by
  let γ := (ℕ × List NatRows) × ℕ × ℕ
  have hL : Primrec (fun q : γ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun q : γ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun q : γ => q.2.2) := Primrec.snd.comp Primrec.snd
  exact hp.comp ((Primrec.fst.comp Primrec.fst).pair
    (((Primrec.list_getD []).comp hL hi).pair ((Primrec.list_getD []).comp hL hj)))

set_option maxHeartbeats 400000 in
def statePathTest (edge : ℕ → NatRows → NatRows → Bool)
    (n b : ℕ) (U V : NatRows) : Bool :=
  let L := enumRows n b
  (rawReach (stateEdge edge) ((n,L),L.length,L.idxOf U)).any (fun i => i == L.idxOf V)

set_option maxHeartbeats 400000 in
lemma primrec_statePathTest {edge : ℕ → NatRows → NatRows → Bool}
    (hp : Primrec (fun q : ℕ × NatRows × NatRows => edge q.1 q.2.1 q.2.2)) :
    Primrec (fun q : ℕ × ℕ × NatRows × NatRows =>
      statePathTest edge q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let γ := ℕ × ℕ × NatRows × NatRows
  have hn : Primrec (fun q : γ => q.1) := Primrec.fst
  have hL : Primrec (fun q : γ => enumRows q.1 q.2.1) :=
    primrec_enumRows.comp hn (Primrec.fst.comp Primrec.snd)
  have hi : Primrec (fun q : γ => (enumRows q.1 q.2.1).idxOf q.2.2.1) :=
    Primrec.list_idxOf.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hL
  have hj : Primrec (fun q : γ => (enumRows q.1 q.2.1).idxOf q.2.2.2) :=
    Primrec.list_idxOf.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hL
  have hN : Primrec (fun q : γ => (enumRows q.1 q.2.1).length) := Primrec.list_length.comp hL
  exact primrec_any
    ((primrec_rawReach (primrec_stateEdge hp)).comp ((hn.pair hL).pair (hN.pair hi)))
    (Primrec.beq.comp₂ Primrec₂.right (hj.comp₂ Primrec₂.left))

set_option maxHeartbeats 400000 in
def rowIndex (L : List NatRows) (U : NatRows) (h : U ∈ L) : Fin L.length :=
  ⟨L.idxOf U,List.idxOf_lt_length_of_mem h⟩

set_option maxHeartbeats 400000 in
lemma getD_rowIndex (L : List NatRows) (U : NatRows) (h : U ∈ L) :
    L.getD (rowIndex L U h).val [] = U := by
  let k := rowIndex L U h
  rw [List.getD_eq_getElem _ _ k.isLt]
  exact List.getElem_idxOf k.isLt

set_option maxHeartbeats 400000 in
lemma bounded_decodeRows {n b : ℕ} {A : NatRows} (hA : A ∈ enumRows n b) :
    ∀ i j, decodeRows n A i j < b := by
  intro i j
  obtain ⟨hlen,hrow⟩ := (mem_enumRows _ _ _).mp hA
  have hi : i.val < A.length := by rw [hlen]; exact i.isLt
  have hor := hrow _ (List.getElem_mem hi)
  have hj : j.val < A[i.val].length := by rw [hor.1]; exact j.isLt
  unfold decodeRows
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
  exact hor.2 _ (List.getElem_mem hj)

set_option maxHeartbeats 400000 in
lemma move_preserves_bound {n b : ℕ} {A B : Mat n ℕ}
    (h : move A B) (ha : ∀ i j, A i j < b) : ∀ i j, B i j < b := by
  intro i j
  rcases h with ⟨σ,hs⟩ | ⟨v,_,hv⟩
  · rw [hs]; exact ha _ _
  · rw [hv]; split <;> apply ha

set_option maxHeartbeats 400000 in
lemma class_preserves_bound {n b : ℕ} {A B : Mat n ℕ}
    (h : Relation.ReflTransGen move A B) (ha : ∀ i j, A i j < b) : ∀ i j, B i j < b := by
  induction h with
  | refl => exact ha
  | tail _ he ih => exact move_preserves_bound he ih

set_option maxHeartbeats 400000 in
lemma statePathTest_correct (edge : ℕ → NatRows → NatRows → Bool)
    (he : ∀ n U V, edge n U V = true ↔ move (decodeRows n U) (decodeRows n V))
    (hR : ∀ (ctx : ℕ × List NatRows) (m) (i j : Fin m),
      j.val ∈ rawReach (stateEdge edge) (ctx,m,i.val) ↔
        Relation.ReflTransGen (fun a b : Fin m => stateEdge edge ctx a.val b.val = true) i j)
    (n b) (U V : NatRows) (hu : U ∈ enumRows n b) (hv : V ∈ enumRows n b) :
    statePathTest edge n b U V = true ↔ sameClass (decodeRows n U) (decodeRows n V) := by
  let L := enumRows n b
  let r (i j : Fin L.length) := stateEdge edge (n,L) i.val j.val = true
  let F (i : Fin L.length) := decodeRows n (L.getD i.val [])
  have hh (i j : Fin L.length) : r i j ↔ move (F i) (F j) := he n _ _
  have hidx (W : NatRows) (hw : W ∈ L) :
      F (rowIndex L W hw) = decodeRows n W := by
    change decodeRows n (L.getD (rowIndex L W hw).val []) = _
    rw [getD_rowIndex]
  have hR' : statePathTest edge n b U V = true ↔
      Relation.ReflTransGen r (rowIndex L U hu) (rowIndex L V hv) := by
    simp only [statePathTest,List.any_eq_true,beq_iff_eq,exists_eq_right]
    exact hR (n,L) L.length (rowIndex L U hu) (rowIndex L V hv)
  rw [hR']
  change Relation.ReflTransGen r (rowIndex L U hu) (rowIndex L V hv) ↔
    Relation.ReflTransGen move (decodeRows n U) (decodeRows n V)
  constructor
  · intro h
    have H (i j : Fin L.length) (h : Relation.ReflTransGen r i j) :
        Relation.ReflTransGen move (F i) (F j) := by
      induction h with
      | refl => exact .refl
      | @tail x y _ hxy ih => exact .tail ih ((hh x y).mp hxy)
    simpa only [hidx] using H _ _ h
  · intro hc
    let ind (A : Mat n ℕ) (hA : ∀ i j, A i j < b) : Fin L.length :=
      rowIndex L (encodeRows A) (encodeRows_mem A hA)
    have hInd (A : Mat n ℕ) (hA : ∀ i j, A i j < b) : F (ind A hA) = A := by
      simpa [ind, decode_encodeRows] using hidx (encodeRows A) (encodeRows_mem A hA)
    have lift (A B : Mat n ℕ) (h : Relation.ReflTransGen move A B)
        (ha : ∀ i j, A i j < b) (hb : ∀ i j, B i j < b) :
        Relation.ReflTransGen r (ind A ha) (ind B hb) := by
      induction h with
      | refl => exact .refl
      | @tail C D hAC hCD ih =>
        have hC := class_preserves_bound hAC ha
        refine .tail (ih hC) ((hh _ _).mpr ?_)
        simpa only [hInd] using hCD
    have hp := lift _ _ hc (bounded_decodeRows hu) (bounded_decodeRows hv)
    have H (W : NatRows) (hw : W ∈ L) :
        ind (decodeRows n W) (bounded_decodeRows hw) = rowIndex L W hw := by
      apply Fin.ext
      change L.idxOf (encodeRows (decodeRows n W)) = L.idxOf W
      rw [encode_decodeRows hw]
    simpa only [H U hu,H V hv] using hp

end OMA.S_mo_401778


namespace OMA.S_mo_401778

set_option maxHeartbeats 400000 in
def entryMove (A : NatRows) (i j : ℕ) : ℕ :=
  (A.getD i []).getD j 0

set_option maxHeartbeats 400000 in
lemma primrec_entryMove : Primrec (fun q : NatRows × ℕ × ℕ => entryMove q.1 q.2.1 q.2.2) :=
  (Primrec.list_getD 0).comp
    ((Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

set_option maxHeartbeats 400000 in
def allRange₁ (n : ℕ) (f : ℕ → Bool) : Bool := !((List.range n).any fun i => !(f i))
set_option maxHeartbeats 400000 in
def allRange₂ (n : ℕ) (f : ℕ → ℕ → Bool) : Bool := allRange₁ n fun i => allRange₁ n (f i)

set_option maxHeartbeats 400000 in
@[simp] lemma allRange₁_true {n : ℕ} {f : ℕ → Bool} :
    allRange₁ n f = true ↔ ∀ i : Fin n, f i.val = true := by
  rw [allRange₁,Bool.not_eq_true',List.any_eq_false]
  simp only [List.mem_range,Bool.not_eq_true',← Bool.not_eq_true,not_not]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i,hi⟩⟩

set_option maxHeartbeats 400000 in
@[simp] lemma allRange₂_true {n : ℕ} {f : ℕ → ℕ → Bool} :
    allRange₂ n f = true ↔ ∀ i j : Fin n, f i.val j.val = true := by
  simp only [allRange₂,allRange₁_true]

set_option maxHeartbeats 400000 in
lemma primrec_allRange₁ {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → Bool}
    (hn : Primrec n) (hf : Primrec₂ f) : Primrec (fun a => allRange₁ (n a) (f a)) :=
  Primrec.not.comp (primrec_any (Primrec.list_range.comp hn) (Primrec.not.comp₂ hf))

set_option maxHeartbeats 400000 in
lemma primrec_allRange₂ {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ → Bool}
    (hn : Primrec n) (hf : Primrec (fun q : α × ℕ × ℕ => f q.1 q.2.1 q.2.2)) :
    Primrec (fun a => allRange₂ (n a) (f a)) := by
  apply primrec_allRange₁ hn
  apply Primrec₂.mk
  apply primrec_allRange₁ (hn.comp Primrec.fst)
  apply Primrec₂.mk
  exact hf.comp
    ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

set_option maxHeartbeats 400000 in
def movePermTest (n : ℕ) (U V : NatRows) (p : List ℕ) : Bool :=
  allRange₂ n fun i j => entryMove V i j == entryMove U (p.getD i 0) (p.getD j 0)

set_option maxHeartbeats 400000 in
lemma primrec_movePermTest :
    Primrec (fun q : ℕ × NatRows × NatRows × List ℕ => movePermTest q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  apply primrec_allRange₂ Primrec.fst
  let γ := (ℕ × NatRows × NatRows × List ℕ) × ℕ × ℕ
  have hU : Primrec (fun q : γ => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hV : Primrec (fun q : γ => q.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hs : Primrec (fun q : γ => q.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hi : Primrec (fun q : γ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun q : γ => q.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.beq.comp (primrec_entryMove.comp (hV.pair (hi.pair hj)))
    (primrec_entryMove.comp (hU.pair
      (((Primrec.list_getD 0).comp hs hi).pair ((Primrec.list_getD 0).comp hs hj))))

set_option maxHeartbeats 400000 in
def sourceSinkTest (n : ℕ) (U : NatRows) (v : ℕ) : Bool :=
  (allRange₁ n fun w => entryMove U v w == 0) ||
  (allRange₁ n fun w => entryMove U w v == 0)

set_option maxHeartbeats 400000 in
lemma primrec_sourceSinkTest :
    Primrec (fun q : ℕ × NatRows × ℕ => sourceSinkTest q.1 q.2.1 q.2.2) := by
  let α := ℕ × NatRows × ℕ
  have hn : Primrec (fun q : α => q.1) := Primrec.fst
  let γ := α × ℕ
  have hU : Primrec (fun q : γ => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun q : γ => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have h₁ : Primrec₂ (fun (q : α) w => entryMove q.2.1 q.2.2 w == 0) :=
    (Primrec.beq.comp (primrec_entryMove.comp (hU.pair (hv.pair Primrec.snd)))
      (Primrec.const 0)).to₂
  have h₂ : Primrec₂ (fun (q : α) w => entryMove q.2.1 w q.2.2 == 0) :=
    (Primrec.beq.comp (primrec_entryMove.comp (hU.pair (Primrec.snd.pair hv)))
      (Primrec.const 0)).to₂
  exact Primrec.or.comp (primrec_allRange₁ hn h₁) (primrec_allRange₁ hn h₂)

set_option maxHeartbeats 400000 in
def reflectionTest (n : ℕ) (U V : NatRows) (v : ℕ) : Bool :=
  sourceSinkTest n U v && (allRange₂ n fun i j =>
    entryMove V i j == (bif ((i == v) || (j == v)) then entryMove U j i else entryMove U i j))

set_option maxHeartbeats 400000 in
lemma primrec_reflectionTest :
    Primrec (fun q : ℕ × NatRows × NatRows × ℕ => reflectionTest q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let α := ℕ × NatRows × NatRows × ℕ
  have hin : Primrec (fun q : α => sourceSinkTest q.1 q.2.1 q.2.2.2) :=
    primrec_sourceSinkTest.comp (Primrec.fst.pair
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  apply Primrec.and.comp hin
  apply primrec_allRange₂ Primrec.fst
  let γ := α × ℕ × ℕ
  have hU : Primrec (fun q : γ => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hV : Primrec (fun q : γ => q.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hv : Primrec (fun q : γ => q.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hi : Primrec (fun q : γ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun q : γ => q.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.beq.comp (primrec_entryMove.comp (hV.pair (hi.pair hj)))
    (Primrec.cond (Primrec.or.comp (Primrec.beq.comp hi hv) (Primrec.beq.comp hj hv))
      (primrec_entryMove.comp (hU.pair (hj.pair hi)))
      (primrec_entryMove.comp (hU.pair (hi.pair hj))))

set_option maxHeartbeats 400000 in
def rowMoveTest (perms : ℕ → List (List ℕ)) (n : ℕ) (U V : NatRows) : Bool :=
  ((perms n).any (movePermTest n U V)) || ((List.range n).any (reflectionTest n U V))

set_option maxHeartbeats 400000 in
lemma primrec_rowMoveTest {perms : ℕ → List (List ℕ)} (hp : Primrec perms) :
    Primrec (fun q : ℕ × NatRows × NatRows => rowMoveTest perms q.1 q.2.1 q.2.2) := by
  let α := ℕ × NatRows × NatRows
  have ha {β : Type} [Primcodable β] :
      Primrec (fun q : α × β => (q.1.1,q.1.2.1,q.1.2.2,q.2)) :=
    (Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  exact Primrec.or.comp
    (primrec_any (hp.comp Primrec.fst) ((primrec_movePermTest.comp ha).to₂))
    (primrec_any (Primrec.list_range.comp Primrec.fst) ((primrec_reflectionTest.comp ha).to₂))

set_option maxHeartbeats 400000 in
def encodingMove {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i).val

set_option maxHeartbeats 400000 in
lemma getD_encodingMove {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (encodingMove σ).getD i.val 0 = (σ i).val := by
  have hi : i.val < (encodingMove σ).length := by simp [encodingMove]
  rw [List.getD_eq_getElem _ _ hi]
  simp [encodingMove]

set_option maxHeartbeats 400000 in
lemma rowMoveTest_correct (perms : ℕ → List (List ℕ))
    (hp : ∀ n p, p ∈ perms n ↔ ∃ σ : Equiv.Perm (Fin n), encodingMove σ = p)
    (n : ℕ) (U V : NatRows) :
    rowMoveTest perms n U V = true ↔ move (decodeRows n U) (decodeRows n V) := by
  have hr (v : Fin n) : reflectionTest n U V v.val = true ↔
      ((∀ w, decodeRows n U v w = 0) ∨ (∀ w, decodeRows n U w v = 0)) ∧
       ∀ i j, decodeRows n V i j =
         if i = v ∨ j = v then decodeRows n U j i else decodeRows n U i j := by
    simp only [reflectionTest,sourceSinkTest,Bool.and_eq_true,Bool.or_eq_true,
      allRange₁_true,allRange₂_true,beq_iff_eq,decodeRows,entryMove]
    refine and_congr Iff.rfl ?_
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    by_cases h : i = v ∨ j = v
    · have hv : (i.val == v.val || j.val == v.val) = true := by
        simpa only [Bool.or_eq_true,beq_iff_eq,Fin.val_inj] using h
      simp [hv,h]
    · have hv : (i.val == v.val || j.val == v.val) = false := by
        apply Bool.eq_false_of_not_eq_true
        simpa only [Bool.or_eq_true,beq_iff_eq,Fin.val_inj] using h
      simp [hv,h]
  have hg (σ : Equiv.Perm (Fin n)) : movePermTest n U V (encodingMove σ) = true ↔
      ∀ i j, decodeRows n V i j = decodeRows n U (σ i) (σ j) := by
    simp only [movePermTest,allRange₂_true,beq_iff_eq,decodeRows,entryMove,getD_encodingMove]
  simp only [rowMoveTest,Bool.or_eq_true,List.any_eq_true,List.mem_range,hp]
  constructor
  · rintro (⟨s,⟨σ,rfl⟩,hs⟩ | ⟨v,hv,hr'⟩)
    · exact Or.inl ⟨σ,(hg σ).mp hs⟩
    · let w : Fin n := ⟨v,hv⟩
      exact Or.inr ⟨w,(hr w).mp hr'⟩
  · rintro (⟨σ,hσ⟩ | ⟨v,hv⟩)
    · exact Or.inl ⟨encodingMove σ,⟨σ,rfl⟩,(hg σ).mpr hσ⟩
    · exact Or.inr ⟨v.val,v.isLt,(hr v).mpr hv⟩

end OMA.S_mo_401778


namespace OMA.S_mo_401778

open Matrix Polynomial

set_option maxHeartbeats 400000 in
def rowSameUsing (edge : ℕ → NatRows → NatRows → Bool)
    (d : List (ℕ × Bool)) (U V : NatRows) :=
  statePathTest edge (d.length-1) (rawBound d) U V

set_option maxHeartbeats 400000 in
lemma primrec_rowSameUsing {edge : ℕ → NatRows → NatRows → Bool}
    (hp : Primrec (fun q : ℕ × NatRows × NatRows => edge q.1 q.2.1 q.2.2)) :
    Primrec (fun q : List (ℕ × Bool) × NatRows × NatRows => rowSameUsing edge q.1 q.2.1 q.2.2) := by
  let γ := List (ℕ × Bool) × NatRows × NatRows
  have hn : Primrec (fun q : γ => q.1.length-1) :=
    Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1)
  exact (primrec_statePathTest hp).comp
    (hn.pair ((primrec_rawBound.comp Primrec.fst).pair Primrec.snd))

set_option maxHeartbeats 400000 in
lemma rowSameUsing_correct (edge : ℕ → NatRows → NatRows → Bool)
    (he : ∀ n U V, edge n U V = true ↔ move (decodeRows n U) (decodeRows n V))
    (p : ℤ[X]) (U V : NatRows)
    (hU : U ∈ enumRows p.natDegree (cap p.natDegree p))
    (hV : V ∈ enumRows p.natDegree (cap p.natDegree p)) :
    rowSameUsing edge (coefficientData p) U V = true ↔
      sameClass (decodeRows p.natDegree U) (decodeRows p.natDegree V) := by
  have hlen : (coefficientData p).length = p.natDegree+1 := by simp [coefficientData]
  rw [rowSameUsing,hlen,Nat.add_sub_cancel,rawBound_coefficientData]
  exact statePathTest_correct edge he (rawReach_correct (stateEdge edge)) _ _ _ _ hU hV

set_option maxHeartbeats 400000 in
lemma exactClassifyFromDetAndMove
    (detAt : ℕ × ℕ × NatRows → ZCode) (hp : Primrec detAt)
    (hdet : ∀ n t L, zval (detAt (n,t,L)) = (polyAlg (decodeRows n L)).eval (t : ℤ))
    (edge : ℕ → NatRows → NatRows → Bool)
    (he : Primrec (fun q : ℕ × NatRows × NatRows => edge q.1 q.2.1 q.2.2))
    (hedge : ∀ n U V, edge n U V = true ↔ move (decodeRows n U) (decodeRows n V)) :
    ∃ classify : List (ℕ × Bool) → Bool, Computable classify ∧
      ∀ p : ℤ[X], (∃ A, realizes p A) →
        (classify (coefficientData p) = true ↔
          ∀ A B, realizes p A → realizes p B → sameClass A B) :=
  exactClassifyOfCertifiedRowTests _ _ (primrec_rowTestUsing primrec_rawOrdered primrec_rawConnected hp)
    (primrec_rowSameUsing he)
    (rowTestUsing_correct rawOrdered rawConnected detAt rawOrdered_correct rawConnected_correct hdet)
    (rowSameUsing_correct edge hedge)

end OMA.S_mo_401778


namespace OMA.S_mo_401778

open Matrix Polynomial

set_option maxHeartbeats 400000 in
def rowZ (L : NatRows) : RawMatrix := L.map (fun r => r.map znat)

set_option maxHeartbeats 400000 in
lemma primrec_rowZ : Primrec rowZ := by
  have h : Primrec (fun r : List ℕ => r.map znat) :=
    Primrec.list_map Primrec.id (primrec_znat.comp₂ Primrec₂.right)
  exact Primrec.list_map Primrec.id (h.comp₂ Primrec₂.right)

set_option maxHeartbeats 400000 in
lemma getD_map_fn {α β : Type} (f : α → β) (L : List α) (i : ℕ) (a : α) :
    (L.map f).getD i (f a) = f (L.getD i a) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map]

set_option maxHeartbeats 400000 in
lemma evalRaw_rowZ (n : ℕ) (L : NatRows) :
    evalRaw n (rowZ L) = integral (decodeRows n L) := by
  ext i j
  change zval (((L.map (fun r => r.map znat)).getD i.val []).getD j.val zzero) =
     (((L.getD i.val []).getD j.val 0 : ℕ) : ℤ)
  have h₁ := getD_map_fn (fun r => r.map znat) L i.val []
  have h₂ := getD_map_fn znat (L.getD i.val []) j.val 0
  rw [show ([] : List ZCode) = ([].map znat) from rfl, h₁,
    show zzero = znat 0 from rfl, h₂, zval_znat]

set_option maxHeartbeats 400000 in
lemma integral_cartan_sum {n : ℕ} (A : Mat n ℕ) :
    integral (cartan A) = ∑ l ∈ Finset.range (n+1), (integral A)^l := by
  let φ : Mat n ℕ →+* Mat n ℤ := (Nat.castRingHom ℤ).mapMatrix
  have hφ (B : Mat n ℕ) : φ B = integral B := rfl
  simp [cartan, ← hφ, map_sum, map_pow]

set_option maxHeartbeats 400000 in
lemma rowZ_charpoly (n : ℕ) (L : NatRows) :
    ((evalRaw n (rowZ L) - 1) *
        (∑ l ∈ Finset.range (n+1), (evalRaw n (rowZ L))^l)ᵀ).charpoly =
      polyAlg (decodeRows n L) := by
  rw [evalRaw_rowZ, ← integral_cartan_sum, polyAlg, ← neg_sub, neg_mul]

end OMA.S_mo_401778

namespace OMA.S_mo_401778
open Matrix Polynomial
set_option maxHeartbeats 650000 in
set_option maxHeartbeats 400000 in
lemma primrec_concreteDetAt_aux :
    Primrec (fun q : ℕ × ℕ × NatRows => rawDet q.1 (rawLetterMatrix q.1 q.2.1 (rowZ q.2.2))) := by
  let α := ℕ × ℕ × NatRows
  have hn : Primrec (fun q : α => q.1) := Primrec.fst
  have ht : Primrec (fun q : α => q.2.1) := Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun q : α => rowZ q.2.2) :=
    primrec_rowZ.comp (Primrec.snd.comp Primrec.snd)
  have hargs : Primrec (fun q : α => (q.1,q.2.1,rowZ q.2.2)) := hn.pair (ht.pair hl)
  have hM : Primrec (fun q : α => rawLetterMatrix q.1 q.2.1 (rowZ q.2.2)) :=
    Primrec.comp
      (f := fun q : ℕ × ℕ × RawMatrix => rawLetterMatrix q.1 q.2.1 q.2.2)
      (g := fun q : α => (q.1,q.2.1,rowZ q.2.2)) primrec_rawLetterMatrix hargs
  exact Primrec.comp
    (f := fun p : ℕ × RawMatrix => rawDet p.1 p.2)
    (g := fun q : α => (q.1,rawLetterMatrix q.1 q.2.1 (rowZ q.2.2)))
    primrec_rawDet (hn.pair hM)

set_option maxHeartbeats 400000 in
def concreteDetAt (q : ℕ × ℕ × NatRows) : ZCode :=
  rawDet q.1 (rawLetterMatrix q.1 q.2.1 (rowZ q.2.2))

set_option maxHeartbeats 400000 in
lemma primrec_concreteDetAt : Primrec concreteDetAt := primrec_concreteDetAt_aux

set_option maxHeartbeats 400000 in
lemma concreteDetAt_correct (n t : ℕ) (L : NatRows) :
    zval (concreteDetAt (n,t,L)) = (polyAlg (decodeRows n L)).eval (t : ℤ) := by
  rw [concreteDetAt,zval_rawDet,evalRaw_letterMatrix,← rowZ_charpoly,Matrix.eval_charpoly]

set_option maxHeartbeats 400000 in
lemma exactOriginalBuild :
    ∃ build : List (ℕ × Bool) → List ℕ, Computable build ∧
      ∀ p : ℤ[X], (∃ A, realizes p A) →
        ∃ A, realizes p A ∧ entries A = build (coefficientData p) :=
  exactBuildFromNumericDet rawOrdered rawConnected concreteDetAt primrec_rawOrdered
    primrec_rawConnected primrec_concreteDetAt rawOrdered_correct rawConnected_correct
    concreteDetAt_correct


set_option maxHeartbeats 400000 in
lemma rawPermList_correct (n : ℕ) (p : List ℕ) :
    p ∈ rawPermList n ↔ ∃ σ : Equiv.Perm (Fin n), encodingMove σ = p := by
  constructor
  · intro hp
    exact exists_permEncoding_of_mem_rawPermList hp
  · rintro ⟨σ,rfl⟩
    exact permEncoding_mem_rawPermList σ

set_option maxHeartbeats 400000 in
lemma exactOriginalClassify :
    ∃ classify : List (ℕ × Bool) → Bool, Computable classify ∧
      ∀ p : ℤ[X], (∃ A, realizes p A) →
        (classify (coefficientData p) = true ↔
          ∀ A B, realizes p A → realizes p B → sameClass A B) :=
  exactClassifyFromDetAndMove concreteDetAt primrec_concreteDetAt concreteDetAt_correct
    (rowMoveTest rawPermList) (primrec_rowMoveTest primrec_rawPermList)
    (rowMoveTest_correct rawPermList rawPermList_correct)


set_option maxHeartbeats 400000 in
theorem solution_proof :
    (∃ build : List (ℕ × Bool) → List ℕ, Computable build ∧
      ∀ p : ℤ[X], (∃ A, realizes p A) →
        ∃ A, realizes p A ∧ entries A = build (coefficientData p)) ∧
    (∃ classify : List (ℕ × Bool) → Bool, Computable classify ∧
      ∀ p : ℤ[X], (∃ A, realizes p A) →
        (classify (coefficientData p) = true ↔
          ∀ A B, realizes p A → realizes p B → sameClass A B)) := by
  exact ⟨exactOriginalBuild, exactOriginalClassify⟩

end OMA.S_mo_401778

open OMA.S_mo_401778 in
set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_401778.main := by
  exact solution_proof

