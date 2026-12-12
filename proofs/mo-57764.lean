import OMAStatements.S_mo_57764
import Mathlib

-- Problem: mo-57764
-- Upstream: https://mathoverflow.net/questions/57764
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_57764
open OMA.S_mo_57764
variable {A G : Type} {R : RingData A} {I : A → Prop} {D : Grp G}

abbrev asRing (B : RingData A) : Ring A :=
  letI : Add A := ⟨B.add⟩
  letI : Mul A := ⟨B.mul⟩
  letI : Neg A := ⟨B.neg⟩
  letI : Zero A := ⟨B.zero⟩
  letI : One A := ⟨B.one⟩
  Ring.ofMinimalAxioms B.add_assoc B.zero_add
    (fun a => (B.add_comm _ _).trans (B.add_neg a)) B.mul_assoc B.one_mul B.mul_one
    B.left_distrib B.right_distrib

lemma ideal (H : TwoSidedIdeal R I) (n : ℕ) : TwoSidedIdeal R (IdealPow R I n) := by
  let _ := asRing R
  constructor
  · cases n
    exact .zero_deg _
    exact .zero_mem _
  · intro x y hx hy
    cases n
    exact .zero_deg _
    exact .add hx hy
  · intro x hx
    cases n
    exact .zero_deg _
    exact .neg hx
  · intro a x hx
    induction hx with
    | zero_deg => exact .zero_deg _
    | zero_mem => change IdealPow R I _ (a * 0); rw [mul_zero]; exact .zero_mem _
    | prod hx hy _ => rw [← R.mul_assoc]; exact .prod (H.mul_left a hx) hy
    | add _ _ hu hv => rw [R.left_distrib]; exact .add hu hv
    | @neg n u _ hu =>
      change IdealPow R I _ (a * -u)
      rw [mul_neg]
      exact .neg hu
  · intro x b hx
    induction hx with
    | zero_deg => exact .zero_deg _
    | zero_mem => change IdealPow R I _ (0 * b); rw [zero_mul]; exact .zero_mem _
    | prod hx _ ih => rw [R.mul_assoc]; exact .prod hx ih
    | add _ _ hu hv => rw [R.right_distrib]; exact .add hu hv
    | @neg n u _ hu =>
      change IdealPow R I _ (-u * b)
      rw [neg_mul]
      exact .neg hu

lemma down (H : TwoSidedIdeal R I) {n x} (hx : IdealPow R I n x) :
    IdealPow R I (n-1) x := by
  induction hx with
  | zero_deg => exact .zero_deg _
  | zero_mem => exact (ideal H _).zero_mem
  | prod _ hy _ => exact (ideal H _).mul_left _ hy
  | add _ _ hu hv => exact (ideal H _).add_mem hu hv
  | neg _ hu => exact (ideal H _).neg_mem hu

lemma times (H : TwoSidedIdeal R I) {m n x y} (hx : IdealPow R I m x)
    (hy : IdealPow R I n y) : IdealPow R I (m+n) (R.mul x y) := by
  let _ := asRing R
  induction hx with
  | zero_deg => rw [Nat.zero_add]; exact (ideal H _).mul_left _ hy
  | zero_mem => change IdealPow R I _ (0 * y); rw [zero_mul]; exact (ideal H _).zero_mem
  | prod hx _ ih => rw [Nat.succ_add, R.mul_assoc]; exact .prod hx ih
  | add _ _ hu hv => rw [R.right_distrib]; exact (ideal H _).add_mem hu hv
  | @neg k u _ hu =>
    change IdealPow R I _ (-u * y)
    rw [neg_mul]
    exact (ideal H _).neg_mem hu

variable (f : AugGroupMap D R I)

lemma first (g : G) : DimSubgroup f 1 g := by
  unfold DimSubgroup
  rw [← R.mul_one (rsub _ _ _)]
  exact .prod (f.aug_mem g) (.zero_deg _)

lemma tensor {T : Type} (S : TensorSqData R T) (g : A) :
    let b := rsub R g R.one
    S.add (S.tmul g g) (S.neg (S.tmul R.one R.one)) =
      S.add (S.add (S.tmul b R.one) (S.tmul R.one b)) (S.tmul b b) := by
  let _ := asRing R
  let _ : Zero T := ⟨S.zero⟩
  let _ : Add T := ⟨S.add⟩
  let _ : Neg T := ⟨S.neg⟩
  let _ : AddCommGroup T := {
    zero := S.zero
    add := S.add
    neg := S.neg
    add_assoc := S.add_assoc
    add_comm := S.add_comm
    zero_add := S.zero_add
    add_zero := fun a => (S.add_comm _ _).trans (S.zero_add a)
    neg_add_cancel := fun a => (S.add_comm _ _).trans (S.add_neg a)
    nsmul := nsmulRec
    zsmul := zsmulRec }
  intro b
  have e : g = R.add b R.one := (sub_add_cancel g 1).symm
  rw [e, S.tmul_add_left, S.tmul_add_right, S.tmul_add_right]
  change (S.tmul b b + S.tmul b 1 + (S.tmul 1 b + S.tmul 1 1)) + -S.tmul 1 1 =
    S.tmul b 1 + S.tmul 1 b + S.tmul b b
  abel

lemma exactComm (g h : G) :
    rsub R (f.toFun (grpComm D g h)) R.one =
    R.mul (ringComm R (rsub R (f.toFun g) R.one) (rsub R (f.toFun h) R.one))
      (f.toFun (D.mul (D.inv g) (D.inv h))) := by
  let _ := asRing R
  let k := D.mul (D.inv g) (D.inv h)
  have e : f.toFun h * f.toFun g * f.toFun k = 1 := by
    change R.mul (R.mul _ _) _ = R.one
    rw [← f.map_mul, ← f.map_mul]
    unfold k
    rw [← D.mul_assoc, D.mul_assoc h g, D.mul_inv, D.mul_one, D.mul_inv, f.map_one]
  unfold grpComm
  rw [D.mul_assoc (D.mul g h), f.map_mul, f.map_mul g h]
  change f.toFun g * f.toFun h * f.toFun k - 1 =
    ((f.toFun g - 1) * (f.toFun h - 1) - (f.toFun h - 1) * (f.toFun g - 1)) * f.toFun k
  calc
    _ = f.toFun g * f.toFun h * f.toFun k - f.toFun h * f.toFun g * f.toFun k := by rw [e]
    _ = _ := by noncomm_ring

variable (H : TwoSidedIdeal R I)
include H

lemma bracket {m n g h} (u : DimSubgroup f m g) (v : DimSubgroup f n h) :
    IdealPow R I (m+n) (ringComm R (rsub R (f.toFun g) R.one) (rsub R (f.toFun h) R.one)) := by
  have w := times H v u
  rw [Nat.add_comm n m] at w
  exact (ideal H _).add_mem (times H u v) ((ideal H _).neg_mem w)

lemma unitMem (n : ℕ) : DimSubgroup f n D.one := by
  unfold DimSubgroup rsub
  rw [f.map_one, R.add_neg]
  exact (ideal H _).zero_mem

lemma productMem {n g h} (u : DimSubgroup f n g) (v : DimSubgroup f n h) :
    DimSubgroup f n (D.mul g h) := by
  let _ := asRing R
  unfold DimSubgroup
  rw [f.map_mul]
  change IdealPow R I n (f.toFun g * f.toFun h - 1)
  rw [show f.toFun g * f.toFun h - 1 = (f.toFun g - 1) * f.toFun h + (f.toFun h - 1) by noncomm_ring]
  exact (ideal H _).add_mem ((ideal H _).mul_right _ u) v

lemma lower {n g} (u : LowerCentral D n g) : DimSubgroup f n g := by
  let _ := asRing R
  induction u with
  | deg_one => exact first f _
  | one_mem => exact unitMem f H _
  | @comm n g h _ ih =>
    unfold DimSubgroup
    rw [exactComm, Nat.add_comm n 1]
    exact (ideal H _).mul_right _ (bracket f H (first f g) ih)
  | mul _ _ a b => exact productMem f H a b
  | @inv n g _ ih =>
    have e : f.toFun g * f.toFun (D.inv g) = 1 := by
      change R.mul _ _ = R.one
      rw [← f.map_mul, D.mul_inv, f.map_one]
    change IdealPow R I _ (f.toFun (D.inv g) - 1)
    rw [show f.toFun (D.inv g) - 1 = -((f.toFun g - 1) * f.toFun (D.inv g)) by
      rw [sub_mul, one_mul, e, neg_sub]]
    exact (ideal H _).neg_mem ((ideal H _).mul_right _ ih)

lemma involution (a : A) (ha : R.mul a (R.add R.one R.one) = R.one)
    (x : G) (hx : D.mul x x = D.one) (m : ℕ) : DimSubgroup f m x := by
  let _ := asRing R
  change a * (1 + 1) = 1 at ha
  have e : f.toFun x * f.toFun x = 1 := by
    change R.mul _ _ = R.one
    rw [← f.map_mul, hx, f.map_one]
  induction m with
  | zero => exact IdealPow.zero_deg _
  | succ m ih =>
    have s : (f.toFun x - 1) * (f.toFun x - 1) = -((1 + 1) * (f.toFun x - 1)) := by
      rw [sub_mul, mul_sub, e, mul_one, one_mul]
      noncomm_ring
    have t : IdealPow R I (m+1) ((f.toFun x - 1) * (f.toFun x - 1)) :=
      .prod (f.aug_mem x) ih
    rw [s] at t
    have w : IdealPow R I (m+1) (a * -(-((1+1)*(f.toFun x - 1)))) :=
      (ideal H _).mul_left a ((ideal H _).neg_mem t)
    rw [neg_neg, ← mul_assoc, ha, one_mul] at w
    exact w

omit H in
lemma heisBound {n g} (u : LowerCentral heisGrp n g) :
    (2 ≤ n → g.a = 0 ∧ g.b = 0) ∧ (3 ≤ n → g = heisGrp.one) := by
  induction u with
  | deg_one => constructor <;> intro h <;> omega
  | one_mem => exact ⟨fun _ => ⟨rfl,rfl⟩, fun _ => rfl⟩
  | @comm n g h _ ih =>
    constructor
    · intro _
      simp only [grpComm, heisGrp]
      constructor <;> ring
    · intro hn
      obtain ⟨ha,hb⟩ := ih.1 (by omega)
      simp only [grpComm, heisGrp, ha, hb, Heis.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
  | mul _ _ u v =>
    constructor
    · intro hn
      simp [heisGrp, (u.1 hn).1, (u.1 hn).2, (v.1 hn).1, (v.1 hn).2]
    · intro hn
      rw [u.2 hn, v.2 hn, heisGrp.one_mul]
  | inv _ u =>
    constructor
    · intro hn
      simp [heisGrp, (u.1 hn).1, (u.1 hn).2]
    · intro hn
      rw [u.2 hn]
      simp [heisGrp]

end OMA.Aux_mo_57764

open OMA.S_mo_57764 OMA.Aux_mo_57764

theorem OMA.solution : type_of% @OMA.S_mo_57764.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A R I H
    refine ⟨ideal H, fun _ _ h => down H h, fun _ _ _ _ => times H, fun _ => tensor, ?_⟩
    intro G D f g h
    let _ := asRing R
    rw [f.map_mul]
    change IdealPow R I 2 (f.toFun g * f.toFun h - 1 - ((f.toFun g - 1) + (f.toFun h - 1)))
    rw [show f.toFun g * f.toFun h - 1 - ((f.toFun g - 1) + (f.toFun h - 1)) =
      (f.toFun g - 1) * (f.toFun h - 1) by noncomm_ring]
    exact .prod (f.aug_mem g) (first f h)
  · intro G A D R I H f
    refine ⟨exactComm f, fun _ _ _ => lower f H, ?_⟩
    intro m n g h u v
    let _ := asRing R
    rw [exactComm]
    let c := ringComm R (rsub R (f.toFun g) R.one) (rsub R (f.toFun h) R.one)
    let k := D.mul (D.inv g) (D.inv h)
    change IdealPow R I _ (c * f.toFun k - c)
    rw [← mul_sub_one]
    exact times H (bracket f H u v) (first f k)
  · intro G A D R I H f a ha
    refine ⟨fun x hx m _ => involution f H a ha x hx m, ?_⟩
    intro g hg
    induction hg with
    | one => exact unitMem f H _
    | invol hx => exact involution f H a ha _ hx _
    | mul _ _ u v => exact productMem f H u v
  · have e : grpComm heisGrp heisX heisY = heisZ := by
      norm_num [grpComm, heisGrp, heisX, heisY, heisZ]
    refine ⟨e, ?_, ?_, fun _ h => (heisBound h).2 le_rfl⟩
    · simp [heisZ, heisGrp]
    · rw [← e]
      exact .comm (.deg_one _)
