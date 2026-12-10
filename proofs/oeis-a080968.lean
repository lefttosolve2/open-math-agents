import OMAStatements.S_oeis_a080968

namespace OMA.X_oeis_a080968

open OMA.S_oeis_a080968

abbrev N (l r : BT) : BT := .node () l r
abbrev z : BT := .nil
abbrev e : BT := N z z
abbrev T := binaryReflect
abbrev P := planeReflect
abbrev app := forestAppend
abbrev stem (x : BT) := N x z

def size : BT → ℕ
  | .nil => 0
  | .node _ l r => size l + size r + 1

def left : BT → BT
  | .nil => z
  | .node _ l _ => l

def right : BT → BT
  | .nil => z
  | .node _ _ r => r

theorem qu (s : BT) : size s = 0 ↔ s = z := by
  cases s <;> simp [size, z]

@[simp] theorem size_nil : size z = 0 := rfl
@[simp] theorem qC (l r : BT) : size (N l r) = size l + size r + 1 := rfl
@[simp] theorem left_node (l r : BT) : left (N l r) = l := rfl
@[simp] theorem right_node (l r : BT) : right (N l r) = r := rfl
@[simp] theorem t_nil : T z = z := rfl
@[simp] theorem qz (l r : BT) : T (N l r) = N (T r) (T l) := rfl
@[simp] theorem p_nil : P z = z := rfl
@[simp] theorem p_node (l r : BT) : P (N l r) = app (P r) (stem (P l)) := rfl
@[simp] theorem nil_app (s : BT) : app z s = s := rfl
@[simp] theorem node_app (l r s : BT) : app (N l r) s = N l (app r s) := rfl

@[simp] theorem app_nil (s : BT) : app s z = s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihr]

theorem qD (u v w : BT) : app (app u v) w = app u (app v w) := by
  induction u with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihr]

@[simp] theorem size_app (u v : BT) : size (app u v) = size u + size v := by
  induction u with
  | nil => simp
  | node a l r ihl ihr => cases a; simp; omega

@[simp] theorem qE (s : BT) : size (T s) = size s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihl, ihr]; omega

@[simp] theorem size_p (s : BT) : size (P s) = size s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihl, ihr]; omega

theorem p_app (u v : BT) : P (app u v) = app (P v) (P u) := by
  induction u with
  | nil => simp
  | node a l r ihl ihr => cases a; simp [ihr, qD]

@[simp] theorem tt (s : BT) : T (T s) = s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihl, ihr]

@[simp] theorem pp (s : BT) : P (P s) = s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [p_app, ihl, ihr]

theorem qt {s : BT} (hs : s ≠ z) : size (left s) < size s := by
  cases s with
  | nil => contradiction
  | node a l r => cases a; simp

theorem q4 (l r : BT) (hr : r ≠ z) :
    size (left (P (N l r))) < size r := by
  have hl : left (app (P r) (stem (P l))) = left (P r) := by
    have h : P r ≠ z := by
      intro he
      exact hr (by simpa using congrArg P he)
    cases hp : P r with
    | nil => exact (h hp).elim
    | node a l' r' => cases a; rfl
  rw [p_node, hl]
  have h : P r ≠ z := by
    intro he
    exact hr (by simpa using congrArg P he)
  simpa using qt h

theorem qp {s : BT} (hs : s ≠ z) : ∃ u c : BT, s = app u (stem c) := by
  induction s with
  | nil => contradiction
  | node a l r ihl ihr =>
    cases a
    by_cases hr : r = z
    · subst r
      exact ⟨z, l, rfl⟩
    · obtain ⟨u, c, hu⟩ := ihr hr
      exact ⟨N l u, c, congrArg (N l) hu⟩

def q1 : BT → BT → BT
  | .nil, v => v
  | .node _ l r, v => N (q1 l v) r

@[simp] theorem leftApp_nil (v : BT) : q1 z v = v := rfl
@[simp] theorem qI (l r v : BT) : q1 (N l r) v = N (q1 l v) r := rfl

@[simp] theorem qH (u v : BT) : size (q1 u v) = size u + size v := by
  induction u with
  | nil => simp
  | node a l r ihl ihr => cases a; simp [ihl]; omega

theorem t_app (u v : BT) : T (app u v) = q1 (T u) (T v) := by
  induction u with
  | nil => simp
  | node a l r ihl ihr => cases a; simp [ihr]

def Q (s : BT) : BT := T (P (T s))

@[simp] theorem q_nil : Q z = z := rfl

@[simp] theorem size_q (s : BT) : size (Q s) = size s := by
  simp [Q]

theorem qF (l r : BT) : Q (N l r) = q1 (Q l) (N z (Q r)) := by
  simp [Q, t_app]

theorem qd {s : BT} (h : s ≠ z) : T s ≠ z := by
  intro he
  exact h (by simpa using congrArg T he)

theorem qq {s : BT} (h : s ≠ z) : P s ≠ z := by
  intro he
  exact h (by simpa using congrArg P he)

theorem qG {s : BT} (h : s ≠ z) : Q s ≠ z :=
  qd (qq (qd h))

theorem qf {l r : BT} (hl : l ≠ z) :
    size r ≤ size (left (Q (N l r))) := by
  rw [qF]
  have hq := qG hl
  cases he : Q l with
  | nil => exact (hq he).elim
  | node a x y => cases a; simp; omega

theorem rttr {s : BT} (h : mapM (mapM s) = s) : P s = Q s := by
  simpa [mapM, Q] using (congrArg P h).symm

theorem qb {s : BT} (h : P s = Q s) : P (T s) = T (P s) := by
  simpa [Q] using (congrArg T h).symm

theorem qr {s : BT} (h : P s = Q s) : P (T s) = Q (T s) := by
  simpa [Q] using qb h

theorem qA {l r : BT} (h : P (N l r) = Q (N l r)) : l = z ∨ r = z := by
  by_contra! hz
  have hP := q4 l r hz.2
  have hQ := qf (r := r) hz.1
  rw [h] at hP
  omega

theorem q6 {l r : BT} {d : Option Direction}
    (h : branchReducedFrom d (N l r) = true) :
    branchReducedFrom (some .left) l = true ∧ branchReducedFrom (some .right) r = true := by
  unfold branchReducedFrom at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

theorem qy {l r : BT} (h : branchReducedFrom (some .left) (N l r) = true) :
    l = z ∨ r ≠ z := by
  unfold branchReducedFrom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem qv {l r : BT} (h : branchReducedFrom (some .right) (N l r) = true) :
    r = z ∨ l ≠ z := by
  unfold branchReducedFrom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem qx (s : BT) :
    branchReducedFrom none (T s) = branchReducedFrom none s ∧
    branchReducedFrom (some .left) (T s) = branchReducedFrom (some .right) s ∧
    branchReducedFrom (some .right) (T s) = branchReducedFrom (some .left) s := by
  induction s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | node a l r ihl ihr =>
    cases a
    have h (x : BT) : T x = z ↔ x = z := by
      constructor
      · intro h
        simpa using congrArg T h
      · intro h
        simp [h]
    simp only [qz, branchReducedFrom, ihr.2.1, ihl.2.2, h, ne_eq]
    constructor
    · exact Bool.and_comm _ _
    · constructor <;> rw [Bool.and_assoc, Bool.and_assoc, Bool.and_comm
        (branchReducedFrom (some .right) r) (branchReducedFrom (some .left) l)]

theorem qc {u : BT} (v : BT) (h : u ≠ z) :
    left (app u v) = left u := by
  cases u with
  | nil => contradiction
  | node a l r => cases a; rfl

theorem qj {r : BT}
    (h : P (N z r) = Q (N z r))
    (hbr : branchReducedFrom (some .right) r = true)
    (hr : r ≠ z) :
    r = e ∨ ∃ a : BT, a ≠ z ∧ r = N a e := by
  obtain ⟨u, c, hu⟩ := qp hr
  have he : N (P c) (app (P u) e) = N z (Q r) := by
    calc
      _ = app (P r) e := by simp [hu, p_app]
      _ = P (N z r) := by simp
      _ = Q (N z r) := h
      _ = _ := by simp [qF]
  have hc : P c = z := congrArg left he
  have hc' : c = z := by simpa using congrArg P hc
  subst c
  have hRest : app (P u) e = Q r := congrArg right he
  cases u with
  | nil => exact Or.inl hu
  | node a l s =>
    cases a
    have hrr : r = N l (app s e) := hu
    have hne : app s e ≠ z := by
      intro hzero
      have hs := congrArg size hzero
      simp at hs
    have hl : l ≠ z := (qv (hrr ▸ hbr)).resolve_left hne
    have hs : s = z := by
      by_contra hs
      have ha : size (left (app (P (N l s)) e)) < size s := by
        rw [qc e (qq (by simp))]
        exact q4 l s hs
      have hb : size (app s e) ≤ size (left (Q r)) := by
        rw [hrr]
        exact qf hl
      rw [hRest] at ha
      simp at hb
      omega
    subst s
    exact Or.inr ⟨l, hl, hrr⟩

abbrev pad (n : ℕ) := symmetryTree (n + 1)

theorem qB (n : ℕ) : pad n ≠ z := by
  simp [symmetryTree, z]

theorem qw (n : ℕ) : T (stem (P (pad n))) = pad (n + 1) := rfl

def q5 (n : ℕ) (a : BT) : Prop :=
  P (N (pad n) (T a)) = N (pad n) (T (P a))

theorem qe {a : BT} (h : P (N z (N a e)) = Q (N z (N a e))) :
    q5 0 a := by
  have ht := qb h
  change P (T (N z (N a e))) = T (P (N z (N a e))) at ht
  have he : T e = e := rfl
  have he' : P e = e := rfl
  have ht' : stem (P (N e (T a))) = stem (N e (T (P a))) := by
    simpa [he, he'] using ht
  exact congrArg left ht'

theorem q2 (n : ℕ) (a : BT) (ha : a ≠ z)
    (hb : branchReducedFrom (some .left) a = true) (h : q5 n a) :
    (a = pad (n + 1) ∧ P (pad (n + 1)) = pad (n + 1)) ∨
      ∃ b : BT, b ≠ z ∧ branchReducedFrom (some .left) b = true ∧
        q5 (n + 1) b ∧ a = N (pad (n + 1)) (T b) := by
  obtain ⟨u, c, hsplit⟩ := qp (qd ha)
  have hshape : N (P c) (app (P u) (stem (P (pad n)))) = N (pad n) (T (P a)) := by
    simpa [q5, hsplit, p_app] using h
  have hc : P c = pad n := congrArg left hshape
  have hc' : c = P (pad n) := by simpa using congrArg P hc
  subst c
  have htail : app (P u) (stem (P (pad n))) = T (P a) := congrArg right hshape
  have hA : a = q1 (T u) (pad (n + 1)) := by
    simpa only [t_app, qw, tt] using congrArg T hsplit
  have hPA : P a = q1 (T (P u)) (pad (n + 1)) := by
    simpa only [t_app, qw, tt] using (congrArg T htail).symm
  cases u with
  | nil =>
    have he : a = pad (n+1) := by simpa using hA
    have hf : P a = pad (n+1) := by simpa using hPA
    exact Or.inl ⟨he, he ▸ hf⟩
  | node lab b rest =>
    cases lab
    have hA' : a = N (q1 (T rest) (pad (n + 1))) (T b) := by simpa using hA
    have hleft : q1 (T rest) (pad (n + 1)) ≠ z := by
      intro hzero
      have hh := congrArg size hzero
      have hn : size (pad (n + 1)) ≠ 0 := mt (qu _).mp (qB _)
      simp at hh
      omega
    have hchecked : branchReducedFrom (some .left)
        (N (q1 (T rest) (pad (n + 1))) (T b)) = true := hA' ▸ hb
    have hTb : T b ≠ z := (qy hchecked).resolve_left hleft
    have hbne : b ≠ z := by
      rintro rfl
      exact hTb rfl
    have hr : rest = z := by
      by_contra hr
      have hs := q4 (q1 (T rest) (pad (n + 1))) (T b) hTb
      rw [← hA', qE] at hs
      have hright : P rest ≠ z := qq hr
      cases he : P rest with
      | nil => exact (hright he).elim
      | node lab x y =>
        cases lab
        simp [he] at hPA
        rw [hPA] at hs
        simp at hs
        omega
    subst rest
    have hA'' : a = N (pad (n+1)) (T b) := by simpa using hA'
    have hPA' : P a = N (pad (n+1)) (T (P b)) := by simpa using hPA
    have hb' : branchReducedFrom (some .left) b = true := by
      rw [← (qx b).2.2]
      exact (q6 hchecked).2
    exact Or.inr ⟨b, hbne, hb', (by rw [q5, ← hA'', hPA']), hA''⟩

def q3 : Prop :=
  ∀ n : ℕ, P (symmetryTree n) = symmetryTree n → n ∈ ({0, 1, 2, 4} : Finset ℕ)

theorem qa (nr : q3) {n : ℕ}
    (h : P (pad (n + 1)) = pad (n + 1)) : n = 0 ∨ n = 2 := by
  have hn := nr (n+2) h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  omega

theorem qg (nr : q3) {n : ℕ} (hn : 3 ≤ n) {a : BT}
    (ha : a ≠ z) (hb : branchReducedFrom (some .left) a = true) (ht : q5 n a) :
    False := by
  induction hs : size a using Nat.strong_induction_on generalizing a n with
  | h k ih =>
    rcases q2 n a ha hb ht with he | ⟨b, hbn, hbr, htw, hA⟩
    · have h := qa nr he.2
      omega
    · have hlt : size b < k := by rw [← hs, hA, qC, qE]; omega
      exact ih (size b) hlt (by omega) hbn hbr htw rfl

abbrev qh : BT := N (pad 2) (T (pad 3))

theorem qm (nr : q3) {a : BT}
    (ha : a ≠ z) (hb : branchReducedFrom (some .left) a = true) (ht : q5 2 a) :
    a = pad 3 := by
  rcases q2 2 a ha hb ht with he | ⟨b, hbn, hbr, htw, hA⟩
  · exact he.1
  · exact (qg nr (by decide) hbn hbr htw).elim

theorem qn (nr : q3) {a : BT}
    (ha : a ≠ z) (hb : branchReducedFrom (some .left) a = true) (ht : q5 1 a) :
    a = qh := by
  rcases q2 1 a ha hb ht with he | ⟨b, hbn, hbr, htw, hA⟩
  · have h := qa nr he.2
    omega
  · rwa [qm nr hbn hbr htw] at hA

theorem qi (nr : q3) {a : BT}
    (ha : a ≠ z) (hb : branchReducedFrom (some .left) a = true) (ht : q5 0 a) :
    a = pad 1 ∨ a = N (pad 1) (T qh) := by
  rcases q2 0 a ha hb ht with he | ⟨b, hbn, hbr, htw, hA⟩
  · exact Or.inl he.1
  · exact Or.inr (hA.trans (congrArg (fun x => N (pad 1) (T x))
      (qn nr hbn hbr htw)))

abbrev qs : BT := N z e
abbrev qo : BT := N z (N (pad 1) e)
abbrev q7 : BT := N z (N (N (pad 1) (T qh)) e)

def q0 : Finset BT :=
  {qs, T qs, qo, T qo, q7, T q7}

theorem q8 (nr : q3) {s : BT} (hn : s ≠ z)
    (hb : branchReducedFrom none (N z s) = true) (h : P (N z s) = Q (N z s)) :
    N z s = qs ∨ N z s = qo ∨ N z s = q7 := by
  rcases qj h (q6 hb).2 hn with rfl | ⟨a, hne, rfl⟩
  · exact Or.inl rfl
  · have hab := (q6 (q6 hb).2).1
    rcases qi nr hne hab (qe h) with ha | ha
    · exact Or.inr (Or.inl (by rw [ha]))
    · exact Or.inr (Or.inr (by rw [ha]))

theorem qk (nr : q3) (s : BT) (hs : contributesTwo s) :
    s ∈ q0 := by
  obtain ⟨hb, hne, h₂⟩ := hs
  have h := rttr h₂
  cases s with
  | nil => exact (hne rfl).elim
  | node a l r =>
    cases a
    rcases qA h with rfl | rfl
    · have hr : r ≠ z := by rintro rfl; exact hne rfl
      rcases q8 nr hr hb h with he | he | he
      all_goals change N z r ∈ q0; rw [he]; simp [q0]
    · have hl : l ≠ z := by rintro rfl; exact hne rfl
      have ht : P (N z (T l)) = Q (N z (T l)) := by simpa using qr h
      have hbt : branchReducedFrom none (N z (T l)) = true := by
        simpa only [qz, t_nil] using (qx (stem l)).1.trans hb
      rcases q8 nr (qd hl) hbt ht with he | he | he
      all_goals
        have hs := congrArg T he
        simp only [qz, tt, t_nil] at hs
        change N l z ∈ q0
        rw [hs]
        simp [q0]

theorem q9 (s : BT) (hs : s ∈ q0) : contributesTwo s := by
  simp only [q0, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold contributesTwo; decide

theorem ql : q0.card = 6 := by decide

theorem count (nr : q3) : Set.ncard {t : BT | contributesTwo t} = 6 := by
  have h : {t : BT | contributesTwo t} = (q0 : Set BT) := by
    ext s
    exact ⟨qk nr s, q9 s⟩
  rw [h, Set.ncard_coe_finset, ql]

end OMA.X_oeis_a080968

theorem OMA.solution : type_of% @OMA.S_oeis_a080968.main := by
  exact OMA.X_oeis_a080968.count
