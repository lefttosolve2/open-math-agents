import OMAStatements.S_oeis_a222763
namespace OMA.A222763Aux

def q0 (b : Bool) : List ℕ → List Bool
  | [] => []
  | x :: xs => List.replicate x b ++ q0 (!b) xs

def q1 (b : Bool) (k : ℕ) : List Bool → List ℕ
  | [] => [k]
  | c :: w => if b = c then q1 b (k+1) w else k :: q1 c 1 w

def q2 : List Bool → List ℕ
  | [] => []
  | b :: w => q1 b 1 w

theorem q3 (b : Bool) (k : ℕ) (w : List Bool) :
    q0 b (q1 b k w) = List.replicate k b ++ w := by
  induction w generalizing b k with
  | nil => simp [q1, q0]
  | cons c w ih =>
    by_cases h : b = c
    · subst c
      simpa [q1, List.replicate_add, List.append_assoc] using ih b (k+1)
    · have hc : (!b) = c := by cases b <;> cases c <;> simp_all
      simp [q1, h, q0, hc, ih]

theorem q4 {b : Bool} {w : List Bool} (h : w.head? = some b) :
    q0 b (q2 w) = w := by
  cases w with
  | nil => simp at h
  | cons c w => simp [q2, ← (by simpa using h : c = b), q3]

theorem q5 (b : Bool) (k : ℕ) (hk : 0 < k) (w : List Bool) :
    ∀ x ∈ q1 b k w, 0 < x := by
  induction w generalizing b k with
  | nil => simpa [q1] using hk
  | cons c w ih =>
    by_cases h : b = c
    · simpa [q1, h] using ih b (k+1) (by omega)
    · simpa [q1,h,hk] using ih c 1 (by omega)

theorem q6 (w : List Bool) : ∀ x ∈ q2 w, 0 < x := by
  cases w with
  | nil => simp [q2]
  | cons b w => exact q5 b 1 (by omega) w

theorem q7 (b : Bool) (p : List ℕ) : (q0 b p).length = p.sum := by
  induction p generalizing b with
  | nil => simp [q0]
  | cons x p ih => simp [q0, ih]

theorem q8 (w : List Bool) : (q2 w).sum = w.length := by
  cases w with
  | nil => rfl
  | cons b w =>
    rw [← q7 b, q4 (b:=b) (by rfl)]

theorem q9 (b : Bool) (m k : ℕ) (w : List Bool) :
    q1 b k (List.replicate m b ++ w) = q1 b (k+m) w := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ, q1, ih]
    congr 1
    omega

theorem qa (b : Bool) (k : ℕ) (p : List ℕ) (hp : ∀ x ∈ p, 0 < x) :
    q1 b k (q0 (!b) p) = k :: p := by
  induction p generalizing b k with
  | nil => rfl
  | cons x p ih =>
    have h : 0 < x := hp x (by simp)
    have hp' : ∀ y ∈ p, 0 < y := fun y hy => hp y (by simp [hy])
    cases x with
    | zero => omega
    | succ x =>
      simp [q0, List.replicate_succ, q1, q9, Nat.add_comm,
        ← ih (!b) (x+1) hp']

theorem qb {b : Bool} {p : List ℕ} (h : ∀ x ∈ p, 0 < x) :
    q2 (q0 b p) = p := by
  cases p with
  | nil => rfl
  | cons x p =>
    have hx := h x (by simp)
    have hp' : ∀ y ∈ p, 0 < y := fun y hy => h y (by simp [hy])
    cases x with
    | zero => omega
    | succ x =>
      simp [q0, List.replicate_succ, q2, q9, qa b _ _ hp',
        Nat.add_comm]

theorem qc (b : Bool) (p : List ℕ) (hn : p ≠ [])
    (hp : ∀ x ∈ p, 0 < x) : (q0 b p).head? = some b := by
  cases p with
  | nil => contradiction
  | cons x p =>
    have hx := hp x (by simp)
    cases x with
    | zero => omega
    | succ x => simp [q0, List.replicate_succ]

theorem qd (b : Bool) (p : List ℕ) (hn : p ≠ [])
    (hp : ∀ x ∈ p, 0 < x) :
    (q0 b p).getLast? = some (if p.length % 2 = 1 then b else !b) := by
  induction p generalizing b with
  | nil => contradiction
  | cons x p ih =>
    have hx := hp x (by simp)
    have hp' : ∀ y ∈ p, 0 < y := fun y hy => hp y (by simp [hy])
    by_cases h : p = []
    · subst p
      simp [q0, List.getLast?_replicate, Nat.ne_of_gt hx]
    · have ht := ih (!b) h hp'
      simp only [q0, List.getLast?_append, ht, Option.some_or, List.length_cons]
      by_cases hpar : p.length % 2 = 1 <;> simp [hpar] <;> omega

theorem qe {b : Bool} {p : List ℕ} (hp : ∀ x ∈ p, 0 < x)
    (hodd : p.length % 2 = 1) :
    (q0 b p).head? = some b ∧ (q0 b p).getLast? = some b := by
  have hn : p ≠ [] := by rintro rfl; simp at hodd
  exact ⟨qc b p hn hp, by simpa [hodd] using qd b p hn hp⟩

theorem qf {b : Bool} {w : List Bool} (hh : w.head? = some b)
    (hl : w.getLast? = some b) : (q2 w).length % 2 = 1 := by
  have hn : q2 w ≠ [] := by
    intro h
    have he := q8 w
    cases w <;> simp_all
  have he := qd b (q2 w) hn (q6 w)
  rw [q4 hh, hl] at he
  by_contra h
  cases b <;> simp_all

end OMA.A222763Aux

namespace OMA.A222763Aux
open OMA.S_oeis_a222763

def qg (b : Bool) : List Bool → List Bool
  | [] => []
  | e :: es => (b != e) :: qg (b != e) es

private theorem qh (a b : Bool) (w : List Bool) :
    edgeChanges (a :: b :: w) = (a != b) :: edgeChanges (b :: w) := rfl

private theorem qi (a b : Bool) : (a != (a != b)) = b := by decide +revert

theorem qj (b : Bool) (xs : List Bool) :
    qg b (edgeChanges (b :: xs)) = xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons c cs ih => simp only [qh, qg, qi, ih]

theorem qk (b : Bool) (es : List Bool) :
    edgeChanges (b :: qg b es) = es := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih => simp only [qg, qh, qi, ih]

def ql : List Bool → List Bool
  | [] => [false]
  | b :: t => false :: (edgeChanges (b :: t) ++ [false])

theorem qm (w : List Bool) : (ql w).length = w.length + 1 := by
  cases w with
  | nil => rfl
  | cons b t => simp [ql, edgeChanges]

theorem qn (w : List Bool) :
    (ql w).head? = some false ∧ (ql w).getLast? = some false := by
  cases w <;> simp [ql, List.getLast?_cons]

theorem qo {w v : List Bool} (hw : w.head? ≠ some true)
    (hv : v.head? ≠ some true) (h : ql w = ql v) : w = v := by
  have hl := congrArg List.length h
  simp only [qm] at hl
  cases w with
  | nil => simpa using hl.symm
  | cons b t =>
    cases v with
    | nil => simp at hl
    | cons c u =>
      cases b <;> cases c <;> simp_all only [List.head?_cons, ne_eq, not_true_eq_false,
        not_false_eq_true, List.cons.injEq, true_and]
      have he : edgeChanges (false :: t) = edgeChanges (false :: u) := by simpa [ql] using h
      simpa only [qj] using congrArg (qg false) he

theorem qp {u : List Bool} (hf : u.head? = some false)
    (hl : u.getLast? = some false) :
    ∃ w, w.head? ≠ some true ∧ ql w = u := by
  cases u with
  | nil => simp at hf
  | cons b xs =>
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst b
    cases xs with
    | nil => exact ⟨[], by decide, rfl⟩
    | cons d ds =>
      obtain ⟨es, he⟩ := List.getLast?_eq_some_iff.mp (show (d :: ds).getLast? = _ from hl)
      exact ⟨false :: qg false es, by simp, by simp [ql, qk, he]⟩

theorem qq (a b : List Bool) (h : a.length = b.length) :
    List.zipWith (· || ·) (a ++ [false]) b = List.zipWith (· || ·) a b := by
  simpa using (List.zipWith_append (f := (· || ·)) (l₁' := [false]) (l₂' := []) h)

theorem qr (w : List Bool) :
    (List.zipWith (· || ·) (ql w) (ql w).tail).count true = marked w := by
  cases w with
  | nil => rfl
  | cons b t =>
    unfold marked
    let e := edgeChanges (b :: t)
    change (List.zipWith (· || ·) ((false :: e) ++ [false]) (e ++ [false])).count true = _
    rw [qq _ _ (by simp)]

end OMA.A222763Aux

namespace OMA.A222763Aux

open OMA.S_oeis_a222763

theorem qs (p : List ℕ) : alternate p % 2 = (p.sum : ℤ) % 2 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [alternate, List.sum_cons, Nat.cast_add]
    omega

theorem qt {n : ℕ} (c : Comps n) : c.val.length % 2 = 1 := by
  have h := qs c.val
  rw [c.property.2.2, c.property.2.1] at h
  omega

end OMA.A222763Aux

namespace OMA.A222763Aux
open OMA.S_oeis_a222763

def qu (b : Bool) (w : List Bool) : ℕ :=
  (List.zipWith (· || ·) (b :: w) w).count true

theorem qv (b c : Bool) (w : List Bool) :
    qu b (c :: w) = (if b || c then 1 else 0) + qu c w := by
  cases b <;> cases c <;> simp [qu, Nat.add_comm]

theorem qw (k : ℕ) (w : List Bool) :
    qu false (List.replicate k false ++ w) = qu false w := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, qv, ih]

theorem qx (k : ℕ) (w : List Bool) (b : Bool) :
    qu b (List.replicate (k+1) true ++ w) = k+1 + qu true w := by
  induction k generalizing b with
  | zero => simp [List.replicate_succ, qv]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, qv, ih]
    simp
    omega

theorem qy (p : List ℕ) (hp : ∀ x ∈ p, 0 < x) (ho : p.length % 2 = 1) :
    qu true (q0 false p) = 1 + qu false (q0 false p) := by
  have hhead := (qe (b := false) hp ho).1
  cases hh : q0 false p <;> simp_all [qv]

theorem qz (p : List ℕ) (hp : ∀ x ∈ p, 0 < x) (ho : p.length % 2 = 1) :
    2 * (qu false (q0 false p) : ℤ) =
      (p.sum : ℤ) - alternate p + (p.length : ℤ) - 1 := by
  induction p using List.twoStepInduction with
  | nil => simp at ho
  | singleton x =>
    simp only [q0, qw]
    simp [alternate, qu]
  | cons_cons x y p ih _ =>
    have hy : 0 < y := hp y (by simp)
    have hp' : ∀ z ∈ p, 0 < z := fun z hz => hp z (by simp [hz])
    simp only [List.length_cons] at ho
    have ho' : p.length % 2 = 1 := by omega
    have hh := ih hp' ho'
    cases y with
    | zero => omega
    | succ y =>
      simp only [q0, Bool.not_false, Bool.not_true, qw, qx,
        qy p hp' ho', List.sum_cons, List.length_cons, alternate, Nat.cast_add,
        Nat.cast_succ]
      omega

theorem qA (p : List ℕ) (hp : ∀ x ∈ p, 0 < x) (ho : p.length % 2 = 1) :
    2 * ((List.zipWith (· || ·) (q0 false p) (q0 false p).tail).count true : ℤ) =
      (p.sum : ℤ) - alternate p + (p.length : ℤ) - 1 := by
  have hh := qz p hp ho
  have hhead := (qe (b := false) hp ho).1
  cases h : q0 false p <;> simp_all [qu]

end OMA.A222763Aux

namespace OMA.A222763Aux
open OMA.S_oeis_a222763

theorem qB (n : ℕ) (w : List Bool) (hw : w.length = 2*n) :
    alternate (q2 (ql w)) = ((q2 (ql w)).length : ℤ) ↔ marked w = n := by
  obtain ⟨hf, hl⟩ := qn w
  have h := qA _ (q6 _) (qf hf hl)
  rw [q4 hf, qr, q8, qm, hw] at h
  omega

def qC (n : ℕ) (w : Arrays n) : Comps n :=
  ⟨q2 (ql w.val), q6 _, by rw [q8, qm, w.property.1],
    (qB n w.val w.property.1).mpr w.property.2.2⟩

theorem toComps_bijective (n : ℕ) : Function.Bijective (qC n) := by
  constructor
  · intro a b he
    apply Subtype.ext
    apply qo a.property.2.1 b.property.2.1
    have h : q2 (ql a.val) = q2 (ql b.val) := congrArg Subtype.val he
    simpa only [q4 (qn a.val).1, q4 (qn b.val).1]
      using congrArg (q0 false) h
  · intro p
    obtain ⟨hf, hl⟩ := qe (b := false) p.property.1 (qt p)
    obtain ⟨w, hw, hd⟩ := qp hf hl
    have hlen := congrArg List.length hd
    rw [qm, q7, p.property.2.1] at hlen
    have hwlen : w.length = 2*n := by omega
    have he : q2 (ql w) = p.val := by rw [hd, qb p.property.1]
    exact ⟨⟨w, hwlen, hw, (qB n w hwlen).mp (he ▸ p.property.2.2)⟩, Subtype.ext he⟩

end OMA.A222763Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a222763.main := by
  exact fun n => Nat.card_congr (Equiv.ofBijective _ (OMA.A222763Aux.toComps_bijective n))
