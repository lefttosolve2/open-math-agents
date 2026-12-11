import OMAStatements.S_mo_345056
import Mathlib

open OMA.S_mo_345056

namespace WedgeProof
universe u

private abbrev group (A : AbGrp.{u}) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  sub x y := A.add x (A.neg y)
  sub_eq_add_neg := by intros; rfl
  nsmul := @nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩)
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

private theorem neg_zero' (A : AbGrp) : A.neg A.zero = A.zero := by
  let _ := group A
  exact neg_zero

private theorem neg_neg' (A : AbGrp) (x : A.Carrier) : A.neg (A.neg x) = x := by
  let _ := group A
  exact neg_neg x

private theorem neg_add' (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  let _ := group A
  exact neg_add x y

private theorem shuffle (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  let _ := group A
  exact add_add_add_comm a b c d

private theorem sign_zero (A : AbGrp) (k : Nat) :
    signAct (A := A) k A.zero = A.zero := by
  unfold signAct
  split <;> simp [neg_zero']

private theorem sign_add (A : AbGrp) (k : Nat) (x y : A.Carrier) :
    signAct (A := A) k (A.add x y) = A.add (signAct k x) (signAct k y) := by
  unfold signAct
  cases k % 2 <;> simp [neg_add']

private theorem sign_neg (A : AbGrp) (k : Nat) (x : A.Carrier) :
    signAct (A := A) k (A.neg x) = A.neg (signAct k x) := by
  unfold signAct
  cases k % 2 <;> rfl

private theorem sign_map {A B : AbGrp} (f : A.Carrier → B.Carrier)
    (hf : ∀ x, f (A.neg x) = B.neg (f x)) (k : Nat) (x : A.Carrier) :
    f (signAct (A := A) k x) = signAct (A := B) k (f x) := by
  unfold signAct
  cases k % 2 <;> simp [hf]

private theorem sign_congr (A : AbGrp) {k l : Nat} (h : k % 2 = l % 2) (x : A.Carrier) :
    signAct (A := A) k x = signAct (A := A) l x := by
  unfold signAct
  rw [h]

private theorem sign_comp (A : AbGrp) (k l : Nat) (x : A.Carrier) :
    signAct (A := A) k (signAct l x) = signAct (A := A) (k + l) x := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hk with hk | hk <;> rcases hl with hl | hl <;>
    have h : (k + l) % 2 = ((k % 2) + (l % 2)) % 2 := Nat.add_mod _ _ _ <;>
    simp [signAct, h, hk, hl, neg_neg']

private theorem sign_cancel (A : AbGrp) (k : Nat) (x : A.Carrier) :
    A.add (signAct k x) (signAct (k + 1) x) = A.zero := by
  rw [← sign_comp]
  change A.add (signAct k x) (signAct k (A.neg x)) = A.zero
  rw [← sign_add, A.add_comm, A.add_left_neg, sign_zero]

private theorem cast_add (B : BigradedDGA) {p r r' s s'} (h : r = r') (k : s = s')
    (x y : (B.obj p r s).Carrier) :
    castB B h k ((B.obj p r s).add x y) =
      (B.obj p r' s').add (castB B h k x) (castB B h k y) := by subst r'; subst s'; rfl

private theorem cast_zero (B : BigradedDGA) {p r r' s s'} (h : r = r') (k : s = s') :
    castB B h k (B.obj p r s).zero = (B.obj p r' s').zero := by subst r'; subst s'; rfl

private theorem cast_neg (B : BigradedDGA) {p r r' s s'} (h : r = r') (k : s = s')
    (x : (B.obj p r s).Carrier) :
    castB B h k ((B.obj p r s).neg x) = (B.obj p r' s').neg (castB B h k x) := by
  subst r'; subst s'; rfl

private theorem cast_sign (B : BigradedDGA) {p r r' s s'} (h : r = r') (k : s = s')
    (l : Nat) (x : (B.obj p r s).Carrier) :
    castB B h k (signAct (A := B.obj p r s) l x) =
      signAct (A := B.obj p r' s') l (castB B h k x) := by subst r'; subst s'; rfl

private theorem cast_cast (B : BigradedDGA) {p r r' r'' s s' s''}
    (h : r = r') (k : s = s') (h' : r' = r'') (k' : s' = s'')
    (x : (B.obj p r s).Carrier) :
    castB B h' k' (castB B h k x) = castB B (h.trans h') (k.trans k') x := by
  subst r'; subst s'; subst r''; subst s''; rfl

private theorem sum_zero (A : AbGrp) (n : Nat) :
    abSum (A := A) n (fun _ => A.zero) = A.zero := by
  induction n <;> simp [abSum, *, A.add_zero]

private theorem sum_add (A : AbGrp) (n : Nat) (f g : Nat → A.Carrier) :
    abSum (A := A) n (fun i => A.add (f i) (g i)) =
      A.add (abSum n f) (abSum n g) := by
  induction n <;> simp [abSum, *, shuffle]

private theorem sum_congr (A : AbGrp) (n : Nat) (f g : Nat → A.Carrier)
    (h : ∀ i ≤ n, f i = g i) : abSum (A := A) n f = abSum n g := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    simp only [abSum, ih (fun i hi => h i (by omega)), h (n+1) (by omega)]

private theorem sum_single (A : AbGrp) (n j : Nat) (x : A.Carrier) (hj : j ≤ n) :
    abSum (A := A) n (fun i => if i = j then x else A.zero) = x := by
  induction n with
  | zero => have : j = 0 := by omega
            subst j
            simp [abSum]
  | succ n ih =>
    by_cases h : n + 1 = j
    · have hzero : abSum (A := A) n (fun i => if i = j then x else A.zero) = A.zero :=
        (sum_congr A n _ _ (fun i hi => if_neg (by omega))).trans (sum_zero A n)
      rw [abSum, if_pos h, hzero, A.zero_add]
    · rw [abSum, if_neg h, A.add_zero, ih (by omega)]

private theorem cast_degree_zero (C : CochainComplex) {i j : Nat} (h : i = j) :
    (h ▸ (C.obj i).zero) = (C.obj j).zero := by subst j; rfl

private theorem cast_degree_d (C : CochainComplex) {i j : Nat} (h : i = j)
    (x : (C.obj i).Carrier) :
    C.d j (h ▸ x) = (congrArg (· + 1) h ▸ C.d i x) := by subst j; rfl

private theorem cup_closed {A B C : CochainComplex} (μ : CochainPairing A B C)
    {p q} (a : Cocycle A p) (b : Cocycle B q) :
    C.d (p+q) (μ.cup a.val b.val) = (C.obj (p+q+1)).zero := by
  rw [μ.leibniz, a.property, b.property, μ.cup_zero_left, μ.cup_zero_right,
    cast_degree_zero, sign_zero (C.obj (p + (q + 1)))]
  exact (C.obj (p+q+1)).add_zero _

private def cup_cycle {A B C : CochainComplex} (μ : CochainPairing A B C)
    {p q} (a : Cocycle A p) (b : Cocycle B q) : Cocycle C (p+q) :=
  ⟨μ.cup a.val b.val, cup_closed μ a b⟩

private theorem cup_rel_left {A B C : CochainComplex} (μ : CochainPairing A B C)
    {p q} (a a' : Cocycle A p) (b : Cocycle B q) (h : CohomRel A p a a') :
    cohomMk (cup_cycle μ a b) = cohomMk (cup_cycle μ a' b) := by
  cases p with
  | zero =>
    have e : a = a' := Subtype.ext h
    rw [e]
  | succ p =>
    obtain ⟨z, hz⟩ := h
    let e : p + 1 + q = p + q + 1 := Nat.add_right_comm p 1 q
    have H : CohomRel C (p+q+1)
        (e ▸ cup_cycle μ a b) (e ▸ cup_cycle μ a' b) := by
      change ∃ w, _ = C.d (p+q) w
      refine ⟨μ.cup z b.val, ?_⟩
      have cast_val (i j : Nat) (k : i = j) (x : Cocycle C i) :
          (k ▸ x).val = (k ▸ x.val) := by subst j; rfl
      have cast_add' (i j : Nat) (k : i = j) (x y : (C.obj i).Carrier) :
          (C.obj j).add (k ▸ x) ((C.obj j).neg (k ▸ y)) =
            (k ▸ (C.obj i).add x ((C.obj i).neg y)) := by subst j; rfl
      rw [cast_val, cast_val, cast_add']
      change (e ▸ (C.obj (p+1+q)).add (μ.cup a.val b.val)
        ((C.obj (p+1+q)).neg (μ.cup a'.val b.val))) = _
      rw [← μ.cup_neg_left, ← μ.cup_add_left, hz, μ.leibniz, b.property,
        μ.cup_zero_right, sign_zero (C.obj (p + (q + 1)))]
      exact ((C.obj (p+q+1)).add_zero _).symm
    have K (i j : Nat) (k : i = j) (x : Cocycle C i) :
        cohomMk (k ▸ x) = (k ▸ cohomMk x) := by subst j; rfl
    have E := Quot.sound H
    change cohomMk (e ▸ cup_cycle μ a b) = cohomMk (e ▸ cup_cycle μ a' b) at E
    rw [K, K] at E
    have inject (i j : Nat) (k : i = j) (x y : Cohom C i) :
        (k ▸ x : Cohom C j) = (k ▸ y) → x = y := by subst j; exact id
    exact inject _ _ e _ _ E

private theorem cup_rel_right {A B C : CochainComplex} (μ : CochainPairing A B C)
    {p q} (a : Cocycle A p) (b b' : Cocycle B q) (h : CohomRel B q b b') :
    cohomMk (cup_cycle μ a b) = cohomMk (cup_cycle μ a b') := by
  cases q with
  | zero =>
    have e : b = b' := Subtype.ext h
    rw [e]
  | succ q =>
    obtain ⟨z, hz⟩ := h
    apply Quot.sound
    change ∃ w, (C.obj (p+(q+1))).add (μ.cup (p := p) (q := q+1) a.val b.val)
      ((C.obj (p+(q+1))).neg (μ.cup (p := p) (q := q+1) a.val b'.val)) = C.d (p+q) w
    refine ⟨signAct (A := C.obj (p+q)) p (μ.cup (p := p) (q := q) a.val z), ?_⟩
    rw [← μ.cup_neg_right (p := p) (q := q+1) a.val b'.val,
      ← μ.cup_add_right (p := p) (q := q+1), hz, sign_map (A := C.obj (p+q)) (B := C.obj (p+q+1)) _ (C.d_neg _),
      μ.leibniz, a.property, μ.cup_zero_left, cast_degree_zero, AbGrp.zero_add, sign_comp (C.obj (p+q+1))]
    exact (sign_congr _ (show (p+p) % 2 = 0 % 2 by omega) _).symm

private def cup_cohom {A B C : CochainComplex} (μ : CochainPairing A B C)
    {p q} : Cohom A p → Cohom B q → Cohom C (p+q) :=
  Quot.lift (fun a => Quot.lift (fun b => cohomMk (cup_cycle μ a b))
    (fun b b' h => cup_rel_right μ a b b' h))
    (fun a a' h => by
      funext β
      induction β using Quot.ind with
      | mk b => exact cup_rel_left μ a a' b h)

variable {B : BigradedDGA.{u}}

private theorem tot_val_sign {p n} (k : Nat) (x : TotObj B p n) (r s) (h : r+s=n) :
    signAct (A := totAbGrp B p n) k x r s h =
      signAct (A := B.obj p r s) k (x r s h) := by
  unfold signAct
  cases k % 2 <;> rfl

private theorem tot_add (B : BigradedDGA) (p n) (x y : TotObj B p n) :
    totD B p n ((totAbGrp B p n).add x y) =
      (totAbGrp B p (n+1)).add (totD B p n x) (totD B p n y) := by
  funext r s h
  cases r <;> cases s <;>
    simp [totD, totAbGrp, B.dh_add, B.dv_add, sign_add, shuffle,
      AbGrp.zero_add, AbGrp.add_zero]

private theorem tot_zero (B : BigradedDGA) (p n : Nat) :
    totD B p n (totAbGrp B p n).zero = (totAbGrp B p (n+1)).zero := by
  funext r s h
  cases r <;> cases s <;>
    simp [totD, totAbGrp, B.dh_zero, B.dv_zero, sign_zero, AbGrp.add_zero]

private theorem tot_neg (B : BigradedDGA) (p n) (x : TotObj B p n) :
    totD B p n ((totAbGrp B p n).neg x) =
      (totAbGrp B p (n+1)).neg (totD B p n x) := by
  funext r s h
  cases r <;> cases s <;>
    simp [totD, totAbGrp, B.dh_neg, B.dv_neg, neg_zero', neg_add', sign_neg,
      AbGrp.zero_add, AbGrp.add_zero]

private theorem tot_sq (B : BigradedDGA) (p n) (x : TotObj B p n) :
    totD B p (n+1) (totD B p n x) = (totAbGrp B p (n+2)).zero := by
  have vSign {r s : Nat} (k : Nat) (a : (B.obj p r s).Carrier) :
      B.dv (signAct (A := B.obj p r s) k a) =
        signAct (A := B.obj p r (s+1)) k (B.dv a) :=
    sign_map B.dv B.dv_neg k a
  have hSign {r s : Nat} (k : Nat) (a : (B.obj p r s).Carrier) :
      B.dh (signAct (A := B.obj p r s) k a) =
        signAct (A := B.obj p (r+1) s) k (B.dh a) :=
    sign_map B.dh B.dh_neg k a
  funext r s h
  rcases r with _ | _ | r <;> rcases s with _ | _ | s <;>
    simp [totD, totAbGrp, B.dh_add, B.dv_add, B.dh_zero, B.dv_zero, B.dh_sq, B.dv_sq,
      AbGrp.zero_add, AbGrp.add_zero, vSign, hSign, ← B.dh_dv, sign_zero,
      sign_cancel]

private def single (B : BigradedDGA) (p n r s : Nat) (_ : r+s=n)
    (x : (B.obj p r s).Carrier) : TotObj B p n :=
  fun i j _ => if h : r = i ∧ s = j then castB B h.1 h.2 x else (B.obj p i j).zero

private theorem single_here {p n r s} (h : r+s=n) (x : (B.obj p r s).Carrier) :
    single B p n r s h x r s h = x := by simp [single, castB]

private theorem single_zero {p n r s} (h : r+s=n) :
    single B p n r s h (B.obj p r s).zero = (totAbGrp B p n).zero := by
  funext i j hij
  simp only [single, totAbGrp]
  split <;> simp [cast_zero]

private theorem single_add {p n r s} (h : r+s=n) (x y : (B.obj p r s).Carrier) :
    single B p n r s h ((B.obj p r s).add x y) =
      (totAbGrp B p n).add (single B p n r s h x) (single B p n r s h y) := by
  funext i j hij
  simp only [single, totAbGrp]
  split <;> simp [cast_add, AbGrp.add_zero]

private theorem single_sign {p n r s} (h : r+s=n) (k) (x : (B.obj p r s).Carrier) :
    single B p n r s h (signAct (A := B.obj p r s) k x) =
      signAct (A := totAbGrp B p n) k (single B p n r s h x) := by
  funext i j hij
  simp only [tot_val_sign, single]
  split <;> simp [cast_sign, sign_zero]

private theorem single_degree {p n m r s} (h : r+s=n) (e : n = m)
    (x : (B.obj p r s).Carrier) :
    (e ▸ single B p n r s h x) = single B p m r s (h.trans e) x := by subst m; rfl

private theorem single_coords {p n r s i j} (h : r+s=n) (e : r=i) (f : s=j)
    (x : (B.obj p r s).Carrier) :
    single B p n i j (by omega) (castB B e f x) = single B p n r s h x := by
  subst i; subst j; rfl

private theorem dh_cast {p r s i j} (e : r=i) (f : s=j) (x : (B.obj p r s).Carrier) :
    B.dh (castB B e f x) = castB B (congrArg (· + 1) e) f (B.dh x) := by
  subst i; subst j; rfl

private theorem dv_cast {p r s i j} (e : r=i) (f : s=j) (x : (B.obj p r s).Carrier) :
    B.dv (castB B e f x) = castB B e (congrArg (· + 1) f) (B.dv x) := by
  subst i; subst j; rfl

private theorem single_d {p n r s} (h : r+s=n) (x : (B.obj p r s).Carrier) :
    totD B p n (single B p n r s h x) =
      (totAbGrp B p (n+1)).add
        (single B p (n+1) (r+1) s (by omega) (B.dh x))
        (single B p (n+1) r (s+1) (by omega) (signAct (A := B.obj p r (s+1)) r (B.dv x))) := by
  funext i j hij
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp only [totD, totAbGrp, single, Nat.add_one, Nat.succ.injEq, Nat.succ_ne_zero,
      false_and, and_false, dite_false]
  · by_cases e : r = 0 ∧ s = j
    · obtain ⟨er, es⟩ := e
      subst r; subst s
      simp [castB, signAct]
    · simp [e, B.dv_zero, sign_zero]
  · by_cases e : r = i ∧ s = 0
    · obtain ⟨er, es⟩ := e
      subst r; subst s
      simp [castB]
    · simp [e, B.dh_zero]
  · by_cases e : r = i ∧ s = j+1
    all_goals by_cases f : r = i+1 ∧ s = j
    · exfalso; omega
    · obtain ⟨er, es⟩ := e
      subst r; subst s
      simp [castB, B.dv_zero, sign_zero]
    · obtain ⟨er, es⟩ := f
      subst r; subst s
      simp [castB, B.dh_zero]
    · simp [e, f, B.dh_zero, B.dv_zero, sign_zero]

private theorem tot_cup_add_left {p t n m} (x y : TotObj B p n) (z : TotObj B t m) :
    totCup B ((totAbGrp B p n).add x y) z =
      (totAbGrp B (p+t) (n+m)).add (totCup B x z) (totCup B y z) := by
  funext i j hij
  simp only [totCup, totAbGrp, ← sum_add]
  apply sum_congr
  intro k hk
  split <;> simp [B.cup_add_left, cast_add, sign_add, AbGrp.add_zero]

private theorem tot_cup_add_right {p t n m} (x : TotObj B p n) (y z : TotObj B t m) :
    totCup B x ((totAbGrp B t m).add y z) =
      (totAbGrp B (p+t) (n+m)).add (totCup B x y) (totCup B x z) := by
  funext i j hij
  simp only [totCup, totAbGrp, ← sum_add]
  apply sum_congr
  intro k hk
  split <;> simp [B.cup_add_right, cast_add, sign_add, AbGrp.add_zero]

private theorem tot_cup_zero_left {p t n m} (z : TotObj B t m) :
    totCup B (totAbGrp B p n).zero z = (totAbGrp B (p+t) (n+m)).zero := by
  funext i j hij
  simp only [totCup, totAbGrp]
  refine Eq.trans ?_ (sum_zero (B.obj (p+t) i j) i)
  apply sum_congr
  intro k hk
  split <;> simp [B.cup_zero_left, cast_zero, sign_zero]

private theorem tot_cup_zero_right {p t n m} (z : TotObj B p n) :
    totCup B z (totAbGrp B t m).zero = (totAbGrp B (p+t) (n+m)).zero := by
  funext i j hij
  simp only [totCup, totAbGrp]
  refine Eq.trans ?_ (sum_zero (B.obj (p+t) i j) i)
  apply sum_congr
  intro k hk
  split <;> simp [B.cup_zero_right, cast_zero, sign_zero]

private theorem cup_cast_back {p t r s v w r' s' v' w'}
    (er : r=r') (es : s=s') (ev : v=v') (ew : w=w')
    (hr : r'+v'=r+v) (hs : s'+w'=s+w)
    (x : (B.obj p r s).Carrier) (y : (B.obj t v w).Carrier) :
    castB B hr hs (B.cup (castB B er es x) (castB B ev ew y)) = B.cup x y := by
  subst r'; subst s'; subst v'; subst w'; rfl

private theorem single_cup {p t n m r s v w} (h : r+s=n) (k : v+w=m)
    (x : (B.obj p r s).Carrier) (y : (B.obj t v w).Carrier) :
    totCup B (single B p n r s h x) (single B t m v w k y) =
      single B (p+t) (n+m) (r+v) (s+w) (by omega)
        (signAct (A := B.obj (p+t) (r+v) (s+w)) (s*v) (B.cup x y)) := by
  funext i j hij
  by_cases e : r+v=i ∧ s+w=j
  · obtain ⟨ei, ej⟩ := e
    subst i; subst j
    rw [single_here]
    unfold totCup
    rw [← sum_single (B.obj (p+t) (r+v) (s+w)) (r+v) r
      (signAct (A := B.obj (p+t) (r+v) (s+w)) (s*v) (B.cup x y)) (by omega)]
    apply sum_congr
    intro l hl
    by_cases el : l = r
    · subst l
      have hs : n-r=s := by omega
      have hv : r+v-r=v := by omega
      have hw : w=s+w-(n-r) := by omega
      have hc : r ≤ r+v ∧ r ≤ n ∧ n-r ≤ s+w := by omega
      simp only [dif_pos hc, single, dif_pos (And.intro hv.symm hw)]
      simp only [true_and, dif_pos hs.symm, if_true]
      rw [cup_cast_back, hs, hv]
    · rw [if_neg el]
      split
      · have hh : ¬(r = l ∧ s = n-l) := by omega
        simp [single, hh, B.cup_zero_left, cast_zero, sign_zero]
      · rfl
  · unfold totCup
    rw [single, dif_neg e]
    refine Eq.trans ?_ (sum_zero (B.obj (p+t) i j) i)
    apply sum_congr
    intro l hl
    split
    · rename_i hc
      by_cases ex : r = l ∧ s = n-l
      · have ey : ¬(v = i-l ∧ w = j-(n-l)) := by omega
        simp [single, ey, B.cup_zero_right, cast_zero, sign_zero]
      · simp [single, ex, B.cup_zero_left, cast_zero, sign_zero]
    · rfl

private theorem tot_ind {p n} (P : TotObj B p n → Prop)
    (hz : P (totAbGrp B p n).zero)
    (ha : ∀ x y, P x → P y → P ((totAbGrp B p n).add x y))
    (hs : ∀ r s (h : r+s=n) x, P (single B p n r s h x))
    (x : TotObj B p n) : P x := by
  let f (i : Nat) : TotObj B p n :=
    if hi : i ≤ n then single B p n i (n-i) (by omega) (x i (n-i) (by omega))
    else (totAbGrp B p n).zero
  have hf (i : Nat) : P (f i) := by
    by_cases hi : i ≤ n
    · have eq : f i = single B p n i (n-i) (by omega) (x i (n-i) (by omega)) := dif_pos hi
      rw [eq]
      exact hs _ _ _ _
    · have eq : f i = (totAbGrp B p n).zero := dif_neg hi
      rw [eq]
      exact hz
  have hsum (m : Nat) : P (abSum (A := totAbGrp B p n) m f) := by
    induction m with
    | zero => exact hf 0
    | succ m ih => exact ha _ _ ih (hf (m+1))
  have eval_sum (m i j : Nat) (h : i+j=n) :
      abSum (A := totAbGrp B p n) m f i j h =
        abSum (A := B.obj p i j) m (fun l => f l i j h) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      exact congrArg (fun z => (B.obj p i j).add z (f (m+1) i j h)) ih
  have e : abSum (A := totAbGrp B p n) n f = x := by
    funext i j h
    rw [eval_sum]
    refine (sum_congr (B.obj p i j) n _ (fun l => if l=i then x i j h
      else (B.obj p i j).zero) ?_).trans (sum_single _ n i _ (by omega))
    intro l hl
    by_cases e : l = i
    · subst l
      rw [if_pos rfl]
      have he : n-i=j := by omega
      have eq : f i = single B p n i (n-i) (by omega) (x i (n-i) (by omega)) :=
        dif_pos (by omega)
      rw [eq]
      exact (dif_pos (And.intro (Eq.refl i) he)).trans (by
        have tx (j' : Nat) (hj' : i+j'=n) (e' : j'=j) :
            castB B (p := p) (Eq.refl i) e' (x i j' hj') = x i j h := by subst j'; rfl
        exact tx _ _ he)
    · have he : ¬(l=i ∧ n-l=j) := fun h => e h.1
      have eq : f l = single B p n l (n-l) (by omega) (x l (n-l) (by omega)) := dif_pos hl
      rw [eq, if_neg e]
      exact dif_neg he
  exact e ▸ hsum n

private theorem degree_add {p n m} (e : n = m) (x y : TotObj B p n) :
    (e ▸ (totAbGrp B p n).add x y) =
      (totAbGrp B p m).add (e ▸ x) (e ▸ y) := by subst m; rfl

private theorem degree_zero {p n m} (e : n = m) :
    (e ▸ (totAbGrp B p n).zero : TotObj B p m) = (totAbGrp B p m).zero := by subst m; rfl

private theorem h_cup {p t r s v w} (x : (B.obj p r s).Carrier) (y : (B.obj t v w).Carrier) :
    B.dh (B.cup x y) =
      (B.obj (p+t) (r+v+1) (s+w)).add
        (castB B (Nat.add_right_comm r 1 v) rfl (B.cup (B.dh x) y))
        (signAct (A := B.obj (p+t) (r+v+1) (s+w)) r (B.cup (r₁ := r) (r₂ := v+1) x (B.dh y))) :=
  B.dh_cup x y

private theorem v_cup {p t r s v w} (x : (B.obj p r s).Carrier) (y : (B.obj t v w).Carrier) :
    B.dv (B.cup x y) =
      (B.obj (p+t) (r+v) (s+w+1)).add
        (castB B rfl (Nat.add_right_comm s 1 w) (B.cup (B.dv x) y))
        (signAct (A := B.obj (p+t) (r+v) (s+w+1)) s (B.cup (s₁ := s) (s₂ := w+1) x (B.dv y))) :=
  B.dv_cup x y

private theorem h_sign {p r s} (k) (x : (B.obj p r s).Carrier) :
    B.dh (signAct (A := B.obj p r s) k x) =
      signAct (A := B.obj p (r+1) s) k (B.dh x) :=
  sign_map B.dh B.dh_neg k x

private theorem v_sign {p r s} (k) (x : (B.obj p r s).Carrier) :
    B.dv (signAct (A := B.obj p r s) k x) =
      signAct (A := B.obj p r (s+1)) k (B.dv x) :=
  sign_map B.dv B.dv_neg k x

private theorem cup_sign_left {p t r s v w} (k) (x : (B.obj p r s).Carrier)
    (y : (B.obj t v w).Carrier) :
    B.cup (signAct (A := B.obj p r s) k x) y =
      signAct (A := B.obj (p+t) (r+v) (s+w)) k (B.cup x y) :=
  sign_map (fun a => B.cup a y) (fun a => B.cup_neg_left a y) k x

private theorem cup_sign_right {p t r s v w} (k) (x : (B.obj p r s).Carrier)
    (y : (B.obj t v w).Carrier) :
    B.cup x (signAct (A := B.obj t v w) k y) =
      signAct (A := B.obj (p+t) (r+v) (s+w)) k (B.cup x y) :=
  sign_map (B.cup x) (fun b => B.cup_neg_right x b) k y

private def Leib {p t n m} (x : TotObj B p n) (y : TotObj B t m) : Prop :=
  totD B (p+t) (n+m) (totCup B x y) =
    (totAbGrp B (p+t) (n+m+1)).add
      (Nat.add_right_comm n 1 m ▸ totCup B (totD B p n x) y)
      (signAct (A := totAbGrp B (p+t) (n+(m+1))) n (totCup B (n₁ := n) (n₂ := m+1) x (totD B t m y)))

private theorem single_leib {p t n m r s v w} (h : r+s=n) (k : v+w=m)
    (x : (B.obj p r s).Carrier) (y : (B.obj t v w).Carrier) :
    Leib (single B p n r s h x) (single B t m v w k y) := by
  unfold Leib
  rw [single_cup, single_d, single_d h, single_d k, tot_cup_add_left, tot_cup_add_right]
  simp only [degree_add, single_cup, h_sign, v_sign, h_cup, v_cup, cup_sign_left, cup_sign_right]
  erw [single_degree, single_degree, sign_add (totAbGrp B (p+t) (n+(m+1))),
    ← single_sign, ← single_sign]
  simp only [sign_comp, sign_add, single_add, ← cast_sign]
  erw [single_coords, single_coords]
  refine (shuffle (totAbGrp B (p+t) (n+m+1)) _ _ _ _).trans ?_
  congr 2
  all_goals try omega
  all_goals
    apply congrArg (single B (p+t) _ _ _ (by omega))
    apply sign_congr
    try simp only [Nat.succ_mul, Nat.mul_succ]
    omega

private theorem total_leib {p t n m} (x : TotObj B p n) (y : TotObj B t m) :
    Leib x y := by
  refine tot_ind (fun a => Leib a y) ?_ ?_ ?_ x
  · simp only [Leib, tot_zero, tot_cup_zero_left, sign_zero]
    erw [degree_zero]
    exact ((totAbGrp B (p+t) (n+m+1)).add_zero _).symm
  · intro a b ha hb
    simp only [Leib, tot_add, tot_cup_add_left, degree_add] at ha hb ⊢
    erw [sign_add (totAbGrp B (p+t) (n+(m+1)))]
    exact (congrArg₂ (totAbGrp B (p+t) (n+m+1)).add ha hb).trans
      (shuffle (totAbGrp B (p+t) (n+m+1)) _ _ _ _)
  · intro r s h a
    refine tot_ind (Leib (single B p n r s h a)) ?_ ?_ ?_ y
    · simp only [Leib, tot_zero, tot_cup_zero_right, sign_zero]
      erw [degree_zero]
      exact ((totAbGrp B (p+t) (n+m+1)).add_zero _).symm
    · intro a' b' ha hb
      simp only [Leib, tot_add, tot_cup_add_right, degree_add] at ha hb ⊢
      erw [sign_add (totAbGrp B (p+t) (n+(m+1)))]
      exact (congrArg₂ (totAbGrp B (p+t) (n+m+1)).add ha hb).trans
        (shuffle (totAbGrp B (p+t) (n+m+1)) _ _ _ _)
    · intro v w k b
      exact single_leib h k a b

private theorem cech_single (B : BigradedDGA) (p n) (x : CechEdgeObj B p n) :
    cechInclFn B p n x = single B p n n 0 rfl x.val := by
  funext r s h
  by_cases hs : s = 0
  · subst s
    have e : r = n := by omega
    subst r
    simp [cechInclFn, single, castB]
  · have e : ¬(n = r ∧ 0 = s) := fun h => hs h.2.symm
    simp [cechInclFn, single, hs, e]

private theorem dolb_single (B : BigradedDGA) (p n) (x : DolbEdgeObj B p n) :
    dolbInclFn B p n x = single B p n 0 n (Nat.zero_add _) x.val := by
  funext r s h
  by_cases hr : r = 0
  · subst r
    have e : s = n := by omega
    subst s
    simp [dolbInclFn, single, castB]
  · have e : ¬(0 = r ∧ n = s) := fun h => hr h.1.symm
    simp [dolbInclFn, single, hr, e]

private theorem cech_d (B : BigradedDGA) (p n) (x : CechEdgeObj B p n) :
    cechInclFn B p (n+1) ((cechEdgeComplex B p).d n x) = totD B p n (cechInclFn B p n x) := by
  rw [cech_single B p (n+1) ((cechEdgeComplex B p).d n x), cech_single B p n x, single_d,
    x.property, sign_zero, single_zero]
  exact ((totAbGrp B p (n+1)).add_zero _).symm

private theorem dolb_d (B : BigradedDGA) (p n) (x : DolbEdgeObj B p n) :
    dolbInclFn B p (n+1) ((dolbEdgeComplex B p).d n x) = totD B p n (dolbInclFn B p n x) := by
  rw [dolb_single B p (n+1) ((dolbEdgeComplex B p).d n x), dolb_single B p n x, single_d,
    x.property, single_zero]
  exact ((totAbGrp B p (n+1)).zero_add _).symm

private theorem cech_cup (B : BigradedDGA) (p t n m) (x : CechEdgeObj B p n) (y : CechEdgeObj B t m) :
    cechInclFn B (p+t) (n+m) ((cechEdgePairing B p t).cup x y) =
      totCup B (cechInclFn B p n x) (cechInclFn B t m y) := by
  rw [cech_single B (p+t) (n+m) ((cechEdgePairing B p t).cup x y),
    cech_single B p n x, cech_single B t m y, single_cup]
  simp [signAct]
  rfl

private theorem dolb_cup (B : BigradedDGA) (p t n m) (x : DolbEdgeObj B p n) (y : DolbEdgeObj B t m) :
    dolbInclFn B (p+t) (n+m) ((dolbEdgePairing B p t).cup x y) =
      totCup B (dolbInclFn B p n x) (dolbInclFn B t m y) := by
  rw [dolb_single B (p+t) (n+m) ((dolbEdgePairing B p t).cup x y),
    dolb_single B p n x, dolb_single B t m y, single_cup]
  rfl

end WedgeProof

open WedgeProof in
theorem OMA.solution : type_of% @OMA.S_mo_345056.main := by
  constructor
  · intro A B C μ
    refine ⟨@cup_cohom A B C μ, ?_, ?_⟩
    · intro p q a b
      exact ⟨cup_closed μ a b, rfl⟩
    · intro A' B' C' μ' cupH' h' f g h hh p q α β
      induction α using Quot.ind with
      | mk a =>
        induction β using Quot.ind with
        | mk b =>
          obtain ⟨hc, eq⟩ := h' (cocycleMap f p a) (cocycleMap g q b)
          change cohomMk (cocycleMap h (p+q) (cup_cycle μ a b)) =
            cupH' (cohomMk (cocycleMap f p a)) (cohomMk (cocycleMap g q b))
          rw [eq]
          exact congrArg cohomMk (Subtype.ext (hh a.val b.val))
  · intro B
    exact ⟨tot_add B, tot_zero B, tot_neg B, tot_sq B, fun _ _ _ _ => total_leib,
      cech_d B, cech_cup B, dolb_d B, dolb_cup B⟩
