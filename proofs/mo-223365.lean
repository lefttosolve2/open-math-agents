import OMAStatements.S_mo_223365

namespace OMA.Mo223365

abbrev Pt := Fin 4 → ℤ
abbrev q0 := Fin 8

def coord (a x y d : ℤ) (j : Fin 4) : ℤ :=
  match j.val with
  | 0 => a
  | 1 => x
  | 2 => y
  | _ => d

def cx (i : q0) : ℤ :=
  match i.val with
  | 2 | 5 => -1
  | 3 | 6 => 1
  | _ => 0

def cy (i : q0) : ℤ :=
  match i.val with
  | 4 => 1
  | 5 | 6 => 4
  | 7 => 3
  | _ => 0

def q1 (h k : ℤ) (p : Pt) : ℤ :=
  p 0 - 2*h*p 1 - 2*k*p 2 + (h^2+k^2-1)*p 3

def q2 (i : q0) (p : Pt) : ℤ :=
  if i = 0 then p 1 + p 3 else if i = 1 then p 3 - p 1 else q1 (cx i) (cy i) p

def q3 (i : q0) : Pt :=
  if i = 0 then coord 4 (-2) 0 0 else if i = 1 then coord 4 2 0 0
  else coord ((cx i)^2+(cy i)^2-1) (cx i) (cy i) 1

def q4 (i : q0) (p : Pt) : Pt := fun k => p k + q2 i p * q3 i k

def q5 (i j : q0) : Prop := q2 j (q3 i) = 0

instance (i j : q0) : Decidable (q5 i j) := inferInstanceAs (Decidable (_ = (0 : ℤ)))

def q6 (p : Pt) : Pt := coord (p 0) (-p 1) (p 2) (p 3)
def flip (i : q0) : q0 :=
  match i.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 5 => 6
  | 6 => 5
  | _ => i
def base : Pt := coord 5 1 0 2

def detPt (p : Pt) : ℤ := p 0*p 3-p 1^2-p 2^2
def q7 (p : Pt) : Prop := 0 < p 3 ∧ 0 < detPt p

theorem q8 (i j : q0) (p : Pt) :
    q2 j (q4 i p) = q2 j p + q2 i p * q2 j (q3 i) := by
  change q2 j (fun k => p k + q2 i p * q3 i k) = _
  generalize q2 i p = m
  by_cases h : j = 0
  · simp only [q2, h, if_true]
    ring
  · simp only [q2, h, if_false]
    split_ifs <;> (try simp only [q1]) <;> ring

theorem q9 : ∀ i : q0, q2 i (q3 i) = -2 := by decide

theorem qa : ∀ i j : q0, q5 i j ↔ q5 j i := by decide

theorem qb (p : Pt) : q6 (q6 p) = p := by
  funext k
  fin_cases k <;> simp [q6, coord]

theorem qc (i : q0) (p : Pt) : q2 (flip i) (q6 p) = q2 i p := by
  fin_cases i <;> norm_num [q2, q6, flip, cx, cy, q1, coord, Fin.ext_iff] <;> ring

theorem qd : ∀ (i : q0) (k : Fin 4),
    q6 (q3 i) k = q3 (flip i) k := by decide

theorem qe (i : q0) (p : Pt) :
    q6 (q4 i p) = q4 (flip i) (q6 p) := by
  funext k
  have h := qd i k
  rw [q4, qc]
  rw [← h]
  fin_cases k <;> simp [q6, coord, q4] <;> ring

theorem qf (i : q0) (p : Pt) : q4 i (q4 i p) = p := by
  funext k
  change (q4 i p) k + q2 i (q4 i p) * q3 i k = p k
  rw [q8, q9]
  unfold q4
  ring

theorem qg (i j : q0) (h : q5 i j) (p : Pt) :
    q4 i (q4 j p) = q4 j (q4 i p) := by
  have h' := (qa i j).mp h
  change q2 j (q3 i) = 0 at h
  change q2 i (q3 j) = 0 at h'
  funext k
  change q4 j p k + q2 i (q4 j p) * q3 i k =
    q4 i p k + q2 j (q4 i p) * q3 j k
  rw [q8, q8, h, h']
  unfold q4
  ring

theorem qh (i : q0) (p : Pt) : detPt (q4 i p) = detPt p := by
  fin_cases i <;> norm_num [detPt, q4, q2, q3, q1, cx, cy, coord] <;> ring

theorem qi (i : q0) (p : Pt) (hp : q7 p) : q7 (q4 i p) := by
  refine ⟨?_, (qh i p).symm ▸ hp.2⟩
  by_cases hi : i = 0
  · simpa [hi, q4, q3, coord] using hp.1
  by_cases hi' : i = 1
  · simpa [hi', q4, q3, coord] using hp.1
  have he : q4 i p 3 * p 3 =
      detPt p + (p 1 - cx i * p 3)^2 + (p 2 - cy i * p 3)^2 := by
    simp [q4, q3, q2, hi, hi', q1, detPt, coord]
    ring
  exact pos_of_mul_pos_left (by rw [he]; have ht := hp.2; positivity) (le_of_lt hp.1)

theorem qj (p : Pt) (hp : q7 p) : q7 (q6 p) := by
  simpa [q7, detPt, q6, coord, neg_sq] using hp

theorem qk (p : Pt) (hp : q7 p) (h k : ℤ)
    (hm : q1 h k p ≤ 0) :
    (p 1-h*p 3)^2 + (p 2-k*p 3)^2 < p 3^2 := by
  have e : q1 h k p * p 3 =
      detPt p + (p 1-h*p 3)^2 + (p 2-k*p 3)^2 - p 3^2 := by
    unfold q1 detPt
    ring
  have hh := mul_nonpos_of_nonpos_of_nonneg hm hp.1.le
  rw [e] at hh
  linarith [hp.2]

theorem ql :
    ∀ i j : q0, (i = 0 ∨ i = 1) → j ≠ 0 → j ≠ 1 → ¬ q5 i j →
      (if i = 0 then 0 ≤ cx j else cx j ≤ 0) := by decide

theorem qm :
    ∀ i j : q0, i ≠ j → i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → ¬ q5 i j →
      4 ≤ (cx i-cx j)^2 + (cy i-cy j)^2 := by decide

theorem qn (i j : q0) (p : Pt) (hp : q7 p)
    (hi : i = 0 ∨ i = 1) (hj : j ≠ 0) (hj' : j ≠ 1) (hc : ¬ q5 i j)
    (hmi : q2 i p ≤ 0) (hmj : q2 j p ≤ 0) : False := by
  have hs := qk p hp (cx j) (cy j) (by simpa [q2, hj, hj'] using hmj)
  have hd := ql i j hi hj hj' hc
  have hxy : (p 1-cx j*p 3)^2 < p 3^2 := by nlinarith [sq_nonneg (p 2-cy j*p 3)]
  rcases hi with rfl | rfl
  · norm_num [q2] at hmi hd
    have hx : p 1-cx j*p 3 ≤ -(p 3) := by
      linarith [mul_nonneg hd hp.1.le]
    nlinarith [mul_nonneg (show 0 ≤ -(p 3)-(p 1-cx j*p 3) by linarith)
      (show 0 ≤ p 3-(p 1-cx j*p 3) by linarith [hp.1])]
  · norm_num [q2] at hmi hd
    have hx : p 3 ≤ p 1-cx j*p 3 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg hd hp.1.le]
    nlinarith [mul_nonneg (show 0 ≤ (p 1-cx j*p 3)-p 3 by linarith)
      (show 0 ≤ p 3+(p 1-cx j*p 3) by linarith [hp.1])]

theorem qo (i j : q0) (p : Pt) (hp : q7 p)
    (hne : i ≠ j) (hc : ¬ q5 i j) (hi : q2 i p ≤ 0) (hj : q2 j p ≤ 0) : False := by
  by_cases hv : i = 0 ∨ i = 1
  · by_cases hw : j = 0 ∨ j = 1
    · rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all [q2] <;> linarith [hp.1]
    · exact qn i j p hp hv (fun h => hw (.inl h))
        (fun h => hw (.inr h)) hc hi hj
  · have hi0 : i ≠ 0 := fun h => hv (.inl h)
    have hi1 : i ≠ 1 := fun h => hv (.inr h)
    by_cases hw : j = 0 ∨ j = 1
    · exact qn j i p hp hw hi0 hi1
        (fun h => hc ((qa j i).mp h)) hj hi
    have hj0 : j ≠ 0 := fun h => hw (.inl h)
    have hj1 : j ≠ 1 := fun h => hw (.inr h)
    have hsi := qk p hp (cx i) (cy i) (by simpa [q2, hi0, hi1] using hi)
    have hsj := qk p hp (cx j) (cy j) (by simpa [q2, hj0, hj1] using hj)
    have hd := qm i j hne hi0 hi1 hj0 hj1 hc
    have hdd := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (p 3))
    have ex : 0 ≤ (2*p 1-(cx i+cx j)*p 3)^2 + (2*p 2-(cy i+cy j)*p 3)^2 := by positivity
    nlinarith only [hsi, hsj, hdd, ex]

def front (i : q0) : List q0 → Prop
  | [] => False
  | j :: w => i = j ∨ (q5 i j ∧ front i w)

def qp : List q0 → Prop
  | [] => True
  | i :: w => ¬ front i w ∧ qp w

def qq {α M : Type*} [Monoid M] (f : α → M) : List α → M
  | [] => 1
  | i :: w => f i * qq f w

theorem qr {α M : Type*} [Monoid M] (f : α → M) (v w : List α) :
    qq f (v ++ w) = qq f v * qq f w := by
  induction v with
  | nil => simp [qq]
  | cons i v ih => simp [qq, ih, mul_assoc]

theorem qs {M : Type*} [Monoid M] (f : q0 → M)
    (hcomm : ∀ i j, q5 i j → f i * f j = f j * f i)
    (i : q0) (w : List q0) (hw : front i w) :
    ∃ v, v.length + 1 = w.length ∧ qq f w = f i * qq f v := by
  induction w with
  | nil => exact False.elim hw
  | cons j w ih =>
    rcases hw with he | ⟨hc, hf⟩
    · subst j
      exact ⟨w, rfl, rfl⟩
    · obtain ⟨v, hv, he⟩ := ih hf
      refine ⟨j :: v, by simpa using congrArg Nat.succ hv, ?_⟩
      simp only [qq, he, ← mul_assoc, hcomm i j hc]

theorem qt {M : Type*} [Monoid M] (f : q0 → M)
    (hcomm : ∀ i j, q5 i j → f i * f j = f j * f i)
    (hsq : ∀ i, f i * f i = 1) (w : List q0) :
    ∃ v, qp v ∧ v.length ≤ w.length ∧ qq f v = qq f w := by
  classical
  induction hwlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    subst n
    cases w with
    | nil => exact ⟨[], trivial, le_rfl, rfl⟩
    | cons i w =>
      have hn : w.length < (i :: w).length := by simp
      obtain ⟨v, hv, hvl, he⟩ := ih w.length hn w rfl
      by_cases hf : front i v
      · obtain ⟨z, hz, hze⟩ := qs f hcomm i v hf
        have hzn : z.length < (i :: w).length := by omega
        obtain ⟨q, hq, hql, hqe⟩ := ih z.length hzn z rfl
        refine ⟨q, hq, by simp only [List.length_cons]; omega, ?_⟩
        rw [hqe, qq, ← he, hze, ← mul_assoc, hsq, one_mul]
      · exact ⟨i :: v, ⟨hf, hv⟩, Nat.succ_le_succ hvl, by simp [qq, he]⟩

abbrev Geom := Function.End Pt

theorem qu (p : Pt) (hp : q7 p) (hp' : ∀ i, 0 < q2 i p)
    (w : List q0) (hw : qp w) :
    let q := qq (M := Geom) q4 w p
    q7 q ∧ ∀ i, (front i w → q2 i q < 0) ∧ (¬ front i w → 0 < q2 i q) := by
  induction w with
  | nil => exact ⟨hp, fun i => ⟨False.elim, fun _ => hp' i⟩⟩
  | cons j w ih =>
    rcases hw with ⟨hjw, hw⟩
    let q := qq (M := Geom) q4 w p
    have ⟨hq, hs⟩ := ih hw
    change q7 q at hq
    change ∀ i, (front i w → q2 i q < 0) ∧ (¬ front i w → 0 < q2 i q) at hs
    change q7 (q4 j q) ∧ _
    have hq' := qi j q hq
    have hjneg : q2 j (q4 j q) < 0 := by
      rw [q8, q9]
      linarith [(hs j).2 hjw]
    refine ⟨hq', fun i => ?_⟩
    change (i = j ∨ (q5 i j ∧ front i w) → q2 i (q4 j q) < 0) ∧
      (¬ (i = j ∨ (q5 i j ∧ front i w)) → 0 < q2 i (q4 j q))
    by_cases hij : i = j
    · subst i
      exact ⟨fun _ => hjneg, fun h => False.elim (h (.inl rfl))⟩
    by_cases hc : q5 i j
    · have ec := (qa i j).mp hc
      change q2 i (q3 j) = 0 at ec
      rw [q8, ec, mul_zero, add_zero]
      simpa [hij, hc] using hs i
    · simp only [hij, hc, false_and, or_self, false_implies, not_false_eq_true, true_implies,
        true_and]
      exact lt_of_not_ge fun h => qo i j (q4 j q) hq' hij hc h hjneg.le

theorem qv {M : Type*} [Monoid M] (f : q0 → M) (u : M)
    (hu : u * u = 1) (hf : ∀ i, u * f i = f (flip i) * u)
    (w : List (Option q0)) :
    ∃ v : List q0, ∃ b : Bool,
      qq (fun r => r.elim u f) w = qq f v * (if b then u else 1) := by
  have hm : ∀ v : List q0, u * qq f v = qq f (v.map flip) * u := by
    intro v
    induction v with
    | nil => simp [qq]
    | cons i v ih =>
      simp only [qq, List.map_cons]
      rw [← mul_assoc, hf, mul_assoc, ih, ← mul_assoc]
  induction w with
  | nil => exact ⟨[], false, by simp [qq]⟩
  | cons i w ih =>
    obtain ⟨v, b, hb⟩ := ih
    cases i with
    | none =>
      refine ⟨v.map flip, !b, ?_⟩
      simp only [qq, Option.elim_none, hb, ← mul_assoc, hm]
      cases b <;> simp [mul_assoc, hu]
    | some i =>
      exact ⟨i :: v, b, by simp [qq, hb, mul_assoc]⟩

open OMA.S_mo_223365
open scoped commutatorElement

def gen : Fin 4 → SurfaceGroup := PresentedGroup.of

theorem qw : ⁅gen 0, gen 1⁆ * ⁅gen 2, gen 3⁆ = 1 := by
  have h : PresentedGroup.mk {surfaceRelator} surfaceRelator = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [surfaceRelator, map_mul, map_commutatorElement, map_commutatorElement] at h
  exact h

def pairA : SurfaceGroup := ⁅gen 0, gen 1⁆
def pairC : SurfaceGroup := gen 1 * gen 0 * (gen 1)⁻¹
def pairF : SurfaceGroup := gen 2 * gen 3 * (gen 2)⁻¹

theorem qx : pairA = gen 3 * pairF⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).2
  apply eq_of_mul_inv_eq_one
  simpa [pairA, pairF, commutatorElement_def, mul_assoc] using qw

abbrev qy := SurfaceGroup × Fin 4
abbrev qz := (Function.End qy)ᵐᵒᵖ

def row {α : Type*} (a b c d : α) (j : Fin 4) : α :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def qA (i : q0) (j : Fin 4) : SurfaceGroup :=
  match i.val with
  | 0 => row pairA 1 pairA⁻¹ 1 j
  | 1 => row 1 pairA 1 pairA⁻¹ j
  | 2 => row (gen 0) (gen 0)⁻¹ pairC pairC⁻¹ j
  | 3 => row (gen 0)⁻¹ (gen 0) pairC⁻¹ pairC j
  | 4 => row (gen 1)⁻¹ (gen 1)⁻¹ (gen 1) (gen 1) j
  | 5 => row (gen 3) (gen 3)⁻¹ pairF pairF⁻¹ j
  | 6 => row (gen 3)⁻¹ (gen 3) pairF⁻¹ pairF j
  | _ => row (gen 2)⁻¹ (gen 2)⁻¹ (gen 2) (gen 2) j

def qB : Fin 4 → Fin 4 := row 1 0 3 2

def qC (i : q0) : Fin 4 → Fin 4 :=
  match i.val with
  | 0 | 1 | 4 | 7 => row 2 3 0 1
  | _ => qB

def qD (i : q0) (x : qy) : qy :=
  (x.1 * qA i x.2, qC i x.2)

def qE (x : qy) : qy := (x.1, qB x.2)

theorem qF (i : q0) (x : qy) :
    qD i (qD i x) = x := by
  obtain ⟨g, k⟩ := x
  fin_cases i <;> fin_cases k <;>
    simp [qD, qA, qC, qB, row, mul_assoc]

theorem qG (x : qy) : qE (qE x) = x := by
  obtain ⟨g, k⟩ := x
  fin_cases k <;> rfl

theorem qH (i : q0) (x : qy) :
    qD i (qE x) = qE (qD (flip i) x) := by
  obtain ⟨g, k⟩ := x
  fin_cases i <;> fin_cases k <;> rfl

theorem qI :
    ∀ i j : q0, i ≤ j → q5 i j →
      (i,j) ∈ ([(0,2),(0,5),(1,3),(1,6),(2,4),(3,4),(5,7),(6,7)] :
        List (q0 × q0)) := by decide

theorem qJ (i j : q0) (hle : i ≤ j) (hc : q5 i j) (x : qy) :
    qD j (qD i x) = qD i (qD j x) := by
  obtain ⟨g, k⟩ := x
  have hm := qI i j hle hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := h <;> fin_cases k <;>
    simp [qD, qA, qC, qB, row, mul_assoc] <;>
    first
    | (simp [pairA, pairC, pairF, commutatorElement_def] <;> group <;> done)
    | (simp [qx, mul_assoc] <;> group)

theorem qK (i j : q0) (hc : q5 i j) (x : qy) :
    qD j (qD i x) = qD i (qD j x) := by
  rcases le_total i j with h | h
  · exact qJ i j h hc x
  · exact (qJ j i h ((qa i j).mp hc) x).symm

abbrev Both := Geom × qz

def qL (i : q0) : Both := (q4 i, MulOpposite.op (qD i))
def qM : Both := (q6, MulOpposite.op qE)

theorem qN (i j : q0) (hc : q5 i j) :
    qL i * qL j = qL j * qL i := by
  exact Prod.ext (funext (qg i j hc))
    (congrArg MulOpposite.op (funext (qK i j hc)))

theorem qO (i : q0) : qL i * qL i = 1 := by
  exact Prod.ext (funext (qf i)) (congrArg MulOpposite.op (funext (qF i)))

theorem qP : qM * qM = 1 := by
  exact Prod.ext (funext qb) (congrArg MulOpposite.op (funext qG))

theorem qQ (i : q0) :
    qM * qL i = qL (flip i) * qM := by
  exact Prod.ext (funext (qe i)) (congrArg MulOpposite.op (funext (qH i)))

def qR (r : Option q0) : Both := r.elim qM qL

def qS (w : List (Option q0)) : Geom := (qq qR w).1
def qT (w : List (Option q0)) : Function.End qy :=
  (qq qR w).2.unop

theorem qU (u v : List (Option q0)) (p : Pt) :
    qS (u ++ v) p = qS u (qS v p) := by
  rw [qS, qr]
  rfl

theorem qV (u v : List (Option q0)) (x : qy) :
    qT (u ++ v) x = qT v (qT u x) := by
  rw [qT, qr]
  rfl

theorem qW (w : List q0) : (qq qL w).1 = qq (M := Geom) q4 w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext p
    change q4 i ((qq qL w).1 p) =
      q4 i ((qq (M := Geom) q4 w) p)
    rw [ih]

theorem qX : q7 base := by unfold q7; decide
theorem qY : ∀ i, 0 < q2 i base := by decide
theorem qZ : ∀ i, 0 < q2 i (q6 base) := by decide

theorem z0 : q6 base ≠ base := by
  intro h
  have e := congrFun h (1 : Fin 4)
  change (-1 : ℤ) = 1 at e
  contradiction

theorem z1 (w : List (Option q0)) (hw : qS w base = base) :
    ∀ x : qy, qT w x = x := by
  obtain ⟨v, b, h⟩ := qv qL qM qP qQ w
  obtain ⟨z, hz, _, he⟩ := qt qL qN qO v
  change qq qR w = _ at h
  rw [← he] at h
  have hg : qq (M := Geom) q4 z (if b then q6 base else base) = base := by
    rw [qS, h] at hw
    cases b
    · change (qq qL z).1 base = base at hw
      change qq (M := Geom) q4 z base = base
      rwa [qW] at hw
    · change (qq qL z).1 (q6 base) = base at hw
      change qq (M := Geom) q4 z (q6 base) = base
      rwa [qW] at hw
  cases z with
  | nil =>
    cases b with
    | false =>
      have h' : qq qR w = 1 := by simpa [qq] using h
      intro x
      rw [qT, h']
      rfl
    | true =>
      change q6 base = base at hg
      exact False.elim (z0 hg)
  | cons i z =>
    let p := if b then q6 base else base
    have hp : q7 p := by
      cases b
      · exact qX
      · exact qj base qX
    have hm : ∀ j, 0 < q2 j p := by
      cases b
      · exact qY
      · exact qZ
    have hneg := ((qu p hp hm (i :: z) hz).2 i).1
      (Or.inl rfl)
    change qq (M := Geom) q4 (i :: z) p = base at hg
    rw [hg] at hneg
    exact False.elim ((not_lt_of_ge (qY i).le) hneg)

open OMA.S_mo_223365
open scoped MatrixGroups commutatorElement
open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) GaussianInt
abbrev SL := SL(2, GaussianInt)
abbrev PSLG := PSL(2, GaussianInt)

def z2 (a b c d : GaussianInt) : Mat :=
  fun i j => if i = 0 then if j = 0 then a else b else if j = 0 then c else d

def z3 (p : Pt) : Mat :=
  z2 ⟨p 0, 0⟩ ⟨p 1, p 2⟩ ⟨p 1, -p 2⟩ ⟨p 3, 0⟩

theorem z4 : Function.Injective z3 := by
  intro p q h
  funext i
  fin_cases i
  · exact congrArg (fun M : Mat => (M 0 0).re) h
  · exact congrArg (fun M : Mat => (M 0 1).re) h
  · exact congrArg (fun M : Mat => (M 0 1).im) h
  · exact congrArg (fun M : Mat => (M 1 1).re) h

def z5 (M : Mat) : Mat := (starRingEnd GaussianInt).mapMatrix M

theorem z6 (M : Mat) (i j : Fin 2) : z5 M i j = star (M i j) := rfl

theorem z7 (A B : Mat) : z5 (A * B) = z5 A * z5 B :=
  (starRingEnd GaussianInt).mapMatrix.map_mul A B

theorem z8 (A : Mat) : z5 (z5 A) = A := by
  ext i j : 1
  simp only [z6, star_star]

theorem z9 (A : Mat) : z5 Aᴴ = (z5 A)ᴴ := by
  ext i j : 1
  simp only [z6, Matrix.conjTranspose_apply]

def za (M : Mat) (H : Mat) : Mat := M * z5 H * Mᴴ

theorem zb (M N H : Mat) :
    za M (za N H) = (M * z5 N) * H * (M * z5 N)ᴴ := by
  simp only [za, z7, z8, z9, Matrix.conjTranspose_mul,
    mul_assoc]

def zc (h : ℤ) : Mat := z2 (-1) ⟨2*h, 0⟩ 0 1

def zd (h k : ℤ) : Mat :=
  z2 ⟨h,k⟩ ⟨1-h^2-k^2,0⟩ 1 ⟨-h,k⟩

theorem ze (a b c d e f g h : GaussianInt) :
    z2 a b c d * z2 e f g h =
      z2 (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

theorem zf (a b c d : GaussianInt) :
    z5 (z2 a b c d) = z2 (star a) (star b) (star c) (star d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem zg (a b c d : GaussianInt) :
    (z2 a b c d)ᴴ = z2 (star a) (star c) (star b) (star d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem zh (h : ℤ) (p : Pt) :
    z3 (coord (p 0-4*h*p 1+4*h^2*p 3) (2*h*p 3-p 1) (p 2) (p 3)) =
      za (zc h) (z3 p) := by
  simp only [z3, zc, za, zf, zg, ze]
  congr 1 <;> apply Zsqrtd.ext <;> simp [coord] <;> ring

theorem zi (h k : ℤ) (p : Pt) :
    let m := q1 h k p
    z3 (coord (p 0+(h^2+k^2-1)*m) (p 1+h*m) (p 2+k*m) (p 3+m)) =
      za (zd h k) (z3 p) := by
  simp only [z3, zd, za, zf, zg, ze]
  congr 1 <;> apply Zsqrtd.ext <;> simp [coord, q1] <;> ring

def zj (i : q0) : Mat :=
  if i = 0 then zc (-1) else
  if i = 1 then zc 1 else
  zd (cx i) (cy i)

theorem zk (i : q0) (p : Pt) :
    z3 (q4 i p) = za (zj i) (z3 p) := by
  by_cases hi : i = 0
  · have he := zh (-1) p
    rw [show q4 i p =
      coord (p 0-4*(-1)*p 1+4*(-1)^2*p 3) (2*(-1)*p 3-p 1) (p 2) (p 3) by
        funext j
        fin_cases j <;> norm_num [hi, q4, q2, q3, coord] <;> first | rfl | ring]
    simpa [zj, hi] using he
  by_cases hj : i = 1
  · have he := zh 1 p
    rw [show q4 i p =
      coord (p 0-4*1*p 1+4*1^2*p 3) (2*1*p 3-p 1) (p 2) (p 3) by
        funext j
        fin_cases j <;> norm_num [hj, q4, q2, q3, coord, Fin.ext_iff] <;> first | rfl | ring]
    simpa [zj, hj] using he
  rw [show q4 i p =
    coord (p 0+((cx i)^2+(cy i)^2-1)*q1 (cx i) (cy i) p)
      (p 1+cx i*q1 (cx i) (cy i) p)
      (p 2+cy i*q1 (cx i) (cy i) p)
      (p 3+q1 (cx i) (cy i) p) by
        funext j
        fin_cases j <;> simp [q4, q2, q3, hi, hj, coord] <;> first | rfl | ring]
  simpa [zj, hi, hj] using zi (cx i) (cy i) p

theorem zl (p : Pt) : z3 (q6 p) = za (zc 0) (z3 p) := by
  simpa [q6] using zh 0 p

def zm (i : Fin 4) : Mat :=
  match i.val with
  | 0 => z2 1 0 (-1) 1
  | 1 => z2 ⟨2,1⟩ ⟨0,-2⟩ 1 ⟨0,-1⟩
  | 2 => z2 ⟨2,3⟩ ⟨8,-6⟩ 1 ⟨0,-3⟩
  | _ => z2 ⟨1,-4⟩ (-16) (-1) ⟨1,4⟩

theorem zn : ∀ i : Fin 4, (zm i).det = 1 := by decide

def slGen (i : Fin 4) : SL := ⟨zm i, zn i⟩

theorem zo :
    ⁅slGen 0, slGen 1⁆ * ⁅slGen 2, slGen 3⁆ = (1 : SL) := by
  apply Subtype.ext
  decide

def zp : SL →* Function.End Mat where
  toFun M H := (M : Mat) * H * (M : Mat)ᴴ
  map_one' := by
    funext H
    change (1 : Mat) * H * (1 : Mat)ᴴ = H
    simp
  map_mul' M N := by
    funext H
    change ((M : Mat) * (N : Mat)) * H * ((M : Mat) * (N : Mat))ᴴ =
      (M : Mat) * ((N : Mat) * H * (N : Mat)ᴴ) * (M : Mat)ᴴ
    simp [mul_assoc]

theorem zq (M : SL) (hM : M ∈ Subgroup.center SL) (H : Mat) :
    zp M H = H := by
  obtain ⟨r, hr, hMr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hM
  have hr' : r ^ 2 = 1 := by simpa using hr
  have e : (r-1)*(r+1) = 0 := by linear_combination hr'
  change (M : Mat) * H * (M : Mat)ᴴ = H
  rw [← hMr]
  rcases mul_eq_zero.mp e with h | h
  · have h' : r = 1 := sub_eq_zero.mp h
    subst r
    change Matrix.scalar (Fin 2) (1 : GaussianInt) * H *
      (Matrix.scalar (Fin 2) (1 : GaussianInt))ᴴ = H
    simp
  · have h' : r = -1 := eq_neg_of_add_eq_zero_left h
    subst r
    change Matrix.scalar (Fin 2) (-1 : GaussianInt) * H *
      (Matrix.scalar (Fin 2) (-1 : GaussianInt))ᴴ = H
    simp only [map_neg, map_one, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
      neg_mul, mul_neg, one_mul, mul_one, neg_neg]

def zr : SL →* PSLG := QuotientGroup.mk' (Subgroup.center SL)

def representation : SurfaceGroup →* PSLG :=
  PresentedGroup.toGroup (f := fun i => zr (slGen i)) (by
    intro r hr
    have er : r = surfaceRelator := Set.mem_singleton_iff.mp hr
    subst r
    simp only [surfaceRelator, map_mul, map_commutatorElement, FreeGroup.lift_apply_of]
    simpa only [map_mul, map_commutatorElement, map_one] using congrArg zr zo)

def zs : FreeGroup (Fin 4) →* SL := FreeGroup.lift slGen
def zt : FreeGroup (Fin 4) →* Function.End Mat := zp.comp zs

theorem zu (x : FreeGroup (Fin 4)) :
    representation (PresentedGroup.mk {surfaceRelator} x) = zr (zs x) := by
  have h : representation.comp (PresentedGroup.mk {surfaceRelator}) = zr.comp zs := by
    apply FreeGroup.ext_hom
    intro i
    change representation (gen i) = zr (FreeGroup.lift slGen (FreeGroup.of i))
    unfold representation gen
    rw [PresentedGroup.toGroup.of, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h x

def zv (i : Fin 4) : List (Option q0) :=
  match i.val with
  | 0 => [some 2, none]
  | 1 => [some 1, some 4]
  | 2 => [some 1, some 7]
  | _ => [some 5, none]

def zw (r : Option q0) : Mat := r.elim (zc 0) zj

theorem zx (r : Option q0) (p : Pt) :
    z3 ((qR r).1 p) = za (zw r) (z3 p) := by
  cases r with
  | none => exact zl p
  | some i => exact zk i p

theorem zy (r s : Option q0) (p : Pt) :
    z3 (qS [r,s] p) =
      (zw r * z5 (zw s)) * z3 p * (zw r * z5 (zw s))ᴴ := by
  change z3 ((qR r).1 ((qR s).1 p)) = _
  rw [zx, zx, zb]

theorem zz (i : Fin 4) (p : Pt) :
    z3 (qS (zv i) p) = zt (FreeGroup.of i) (z3 p) := by
  change z3 (qS (zv i) p) =
    zp (FreeGroup.lift slGen (FreeGroup.of i)) (z3 p)
  rw [FreeGroup.lift_apply_of]
  change z3 (qS (zv i) p) = zm i * z3 p * (zm i)ᴴ
  fin_cases i
  · change z3 (qS [some 2, none] p) = _
    rw [zy, show zw (some 2) * z5 (zw none) = zm 0 by decide] <;> rfl
  · change z3 (qS [some 1, some 4] p) = _
    rw [zy, show zw (some 1) * z5 (zw (some 4)) = zm 1 by decide] <;> rfl
  · change z3 (qS [some 1, some 7] p) = _
    rw [zy, show zw (some 1) * z5 (zw (some 7)) = zm 2 by decide] <;> rfl
  · change z3 (qS [some 5, none] p) = _
    rw [zy, show zw (some 5) * z5 (zw none) = zm 3 by decide] <;> rfl

theorem zA (i : Fin 4) (x : SurfaceGroup) :
    qT (zv i) (x,0) = (x * gen i,0) := by
  fin_cases i
  · rfl
  · change (x * 1 * gen 1, (0 : Fin 4)) = (x * gen 1, 0)
    simp
  · change (x * 1 * gen 2, (0 : Fin 4)) = (x * gen 2, 0)
    simp
  · rfl

open OMA.S_mo_223365

theorem zB {α M : Type*} [Monoid M] (f : α → M)
    (hsq : ∀ i, f i * f i = 1) (w : List α) :
    qq f w * qq f w.reverse = 1 := by
  induction w with
  | nil => simp [qq]
  | cons i w ih =>
    simp only [List.reverse_cons, qr, qq, mul_one, ← mul_assoc]
    rw [mul_assoc (f i) (qq f w), ih, mul_one, hsq]

theorem zC (i : Option q0) : qR i * qR i = 1 := by
  cases i with
  | none => exact qP
  | some i => exact qO i

theorem zD (g : FreeGroup (Fin 4)) :
    ∃ w : List (Option q0),
      (∀ p : Pt, z3 (qS w p) = zt g (z3 p)) ∧
      (∀ x : SurfaceGroup, qT w (x,0) = (x * PresentedGroup.mk {surfaceRelator} g,0)) := by
  refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
  · refine ⟨[], ?_, ?_⟩
    · intro p
      rw [map_one]
      rfl
    · intro x
      simp only [map_one, mul_one]
      rfl
  · intro i
    exact ⟨zv i, zz i, zA i⟩
  · intro i hi
    obtain ⟨w, hgeom, hread⟩ := hi
    let g := FreeGroup.of i
    have hw := zB qR zC w
    refine ⟨w.reverse, ?_, ?_⟩
    · intro p
      have e : qS w (qS w.reverse p) = p :=
        congrArg (fun z : Both => z.1 p) hw
      have hp : zt g (z3 (qS w.reverse p)) = z3 p :=
        (hgeom _).symm.trans (congrArg z3 e)
      calc
        z3 (qS w.reverse p) =
            zt g⁻¹ (zt g (z3 (qS w.reverse p))) := by
          change _ = (zt g⁻¹ * zt g) _
          rw [← map_mul, inv_mul_cancel, map_one]
          rfl
        _ = zt g⁻¹ (z3 p) := congrArg (zt g⁻¹) hp
    · intro x
      let a := PresentedGroup.mk {surfaceRelator} g
      have e : qT w.reverse (qT w (x*a⁻¹,0)) = (x*a⁻¹,0) :=
        congrArg (fun z : Both => z.2.unop (x*a⁻¹,0)) hw
      rw [hread] at e
      simpa only [mul_assoc, inv_mul_cancel, mul_one, map_inv, a, g] using e
  · intro x y hx hy
    obtain ⟨u, hu, hu'⟩ := hx
    obtain ⟨v, hv, hv'⟩ := hy
    refine ⟨u ++ v, ?_, ?_⟩
    · intro p
      rw [qU, hu, hv, map_mul]
      rfl
    · intro q
      rw [qV, hu', hv', map_mul, mul_assoc]

theorem zE : Function.Injective representation := by
  apply (injective_iff_map_eq_one representation).2
  intro x hx
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective {surfaceRelator} x
  rw [zu] at hx
  have hcent := (QuotientGroup.eq_one_iff (N := Subgroup.center SL) (zs g)).mp hx
  obtain ⟨w, hgeom, hread⟩ := zD g
  have hw : qS w base = base :=
    z4 ((hgeom base).trans (zq (zs g) hcent (z3 base)))
  have h := z1 w hw (1,0)
  rw [hread, one_mul] at h
  exact congrArg Prod.fst h

end OMA.Mo223365

theorem OMA.solution : type_of% @OMA.S_mo_223365.main :=
  ⟨OMA.Mo223365.representation, OMA.Mo223365.zE⟩
