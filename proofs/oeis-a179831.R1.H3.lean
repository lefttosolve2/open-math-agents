import OMAReductions.R_oeis_a179831_R1

-- Step oeis-a179831.R1.H3: hypothesis H3 of reduction oeis-a179831.R1
-- Credit: @nunukim
-- H3 := ∀ n : ℕ, 164 < n → entry n = true

namespace A179831H3
open OMA.S_oeis_a179831

/-- Binary trees: the row is `1` followed by the preorder code (`1` = fork, `0` = leaf). -/
inductive T
  | L
  | F (l r : T)
open T

/-- `C t e`, `E t`, `D t`: reading two code bits per node, with the code of `t` at an even
offset (`C`, the rest of the result is `e`), at an odd offset (`E`), and for a pair (`D`). -/
def R : T → (T → T) × T × T
  | L => (id, F L L, L)
  | F l b =>
    ((fun e => match l with
        | L => F ((R b).1 e) L
        | F _ _ => F (R l).2.2 ((R b).1 e)),
      F L ((R l).1 (R b).2.1), (R l).1 (R b).2.1)

def C (t : T) : T → T := (R t).1
def E (t : T) : T := (R t).2.1
def D (t : T) : T := (R t).2.2

theorem C_FL (b e : T) : C (F L b) e = F (C b e) L := rfl
theorem C_FF (x y b e : T) : C (F (F x y) b) e = F (D (F x y)) (C b e) := rfl
theorem E_F (a b : T) : E (F a b) = F L (D (F a b)) := rfl
theorem D_F (a b : T) : D (F a b) = C a (E b) := rfl

/-- The base four digits (lowest first) matching `C`, `E`, `D`. -/
def Q : T → List ℕ × List ℕ × List ℕ
  | L => ([], [0], [])
  | F l b =>
    ((Q b).1 ++ (match l with
        | L => [2]
        | F _ _ => (Q l).2.2 ++ [3]),
      ((Q b).2.1 ++ (Q l).1) ++ [1], (Q b).2.1 ++ (Q l).1)

def hp (t : T) : List ℕ := (Q t).1
def qe (t : T) : List ℕ := (Q t).2.1
def qd (t : T) : List ℕ := (Q t).2.2

theorem hp_FL (b : T) : hp (F L b) = hp b ++ [2] := rfl
theorem hp_FF (x y b : T) : hp (F (F x y) b) = hp b ++ (qd (F x y) ++ [3]) := rfl
theorem qe_F (a b : T) : qe (F a b) = qd (F a b) ++ [1] := rfl
theorem qd_F (a b : T) : qd (F a b) = qe b ++ hp a := rfl

/-- The preorder code, last bit first. -/
def rc : T → List ℕ
  | L => [0]
  | F l r => rc r ++ rc l ++ [1]

def ex (d : List ℕ) : List ℕ := d.flatMap fun x => [x % 2, x / 2]

theorem ex_app (a b : List ℕ) : ex (a ++ b) = ex a ++ ex b := List.flatMap_append

theorem X (t : T) : rc t = 0 :: ex (hp t) ∧ ex (qe t) = rc t ++ [0] ∧
    (match t with
      | L => True
      | F a b => ex (qd t) = rc b ++ rc a) := by
  induction t with
  | L => exact ⟨rfl, rfl, trivial⟩
  | F l b ihl ihb =>
    have h3 : ex (qd (F l b)) = rc b ++ rc l := by
      rw [qd_F, ex_app, ihb.2.1, ihl.1]; simp
    refine ⟨?_, ?_, h3⟩
    · cases l with
      | L =>
        show rc b ++ rc L ++ [1] = 0 :: ex (hp (F L b))
        rw [hp_FL, ex_app, ihb.1]; simp [ex, rc]
      | F x y =>
        show rc b ++ rc (F x y) ++ [1] = 0 :: ex (hp (F (F x y) b))
        rw [hp_FF, ex_app, ex_app, ihl.2.2, ihb.1]
        show _ ++ (rc y ++ rc x ++ [1]) ++ [1] = _
        simp [ex]
    · rw [qe_F, ex_app, h3]
      show _ = rc b ++ rc l ++ [1] ++ [0]
      simp [ex]

theorem rc_lt (t : T) : ∀ a ∈ rc t, a < 2 := by
  induction t with
  | L => simp [rc]
  | F l r ihl ihr =>
    intro a ha
    simp only [rc, List.mem_append, List.mem_singleton] at ha
    rcases ha with (h | h) | h
    · exact ihr a h
    · exact ihl a h
    · omega

theorem Qlt (t : T) : (∀ a ∈ hp t, a < 4) ∧ (∀ a ∈ qe t, a < 4) ∧ (∀ a ∈ qd t, a < 4) := by
  induction t with
  | L => exact ⟨by simp [hp, Q], by simp [qe, Q], by simp [qd, Q]⟩
  | F l b ihl ihb =>
    have h3 : ∀ a ∈ qd (F l b), a < 4 := by
      rw [qd_F]; intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact ihb.2.1 a h
      · exact ihl.1 a h
    refine ⟨?_, ?_, h3⟩
    · cases l with
      | L =>
        rw [hp_FL]; intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with h | h
        · exact ihb.1 a h
        · omega
      | F x y =>
        rw [hp_FF]; intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with h | h | h
        · exact ihb.1 a h
        · exact ihl.2.2 a h
        · omega
    · rw [qe_F]; intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with h | h
      · exact h3 a h
      · omega

/-- The word of a tree. -/
def w (t : T) : Word := ⟨Nat.ofDigits 2 (rc t), (rc t).length⟩

theorem w_L : w L = leaf := by simp [w, rc, leaf]

theorem w_F (l r : T) : fork (w l) (w r) = w (F l r) := by
  simp only [fork, w, rc, Nat.ofDigits_append, List.length_append, Nat.ofDigits_singleton,
    List.length_singleton]
  congr 1
  · ring
  · ring

def mach (d : List ℕ) (st : List Word) : List Word := d.foldl (fun s x => baseFourStep x s) st

theorem mach_app (a b : List ℕ) (st : List Word) : mach (a ++ b) st = mach b (mach a st) :=
  List.foldl_append ..

theorem mach_one (d : ℕ) (st : List Word) : mach [d] st = baseFourStep d st := rfl

theorem M (t : T) : (∀ e st, mach (hp t) (w e :: st) = w (C t e) :: st) ∧
    (∀ st, mach (qe t) st = w (E t) :: st) ∧
    (match t with
      | L => True
      | F _ _ => ∀ st, mach (qd t) st = w (D t) :: st) := by
  induction t with
  | L =>
    refine ⟨fun e st => rfl, fun st => ?_, trivial⟩
    show baseFourStep 0 st = w (F L L) :: st
    rw [← w_F, w_L]; rfl
  | F l b ihl ihb =>
    have h3 : ∀ st, mach (qd (F l b)) st = w (D (F l b)) :: st := by
      intro st; rw [qd_F, mach_app, ihb.2.1, ihl.1, D_F]
    refine ⟨?_, ?_, h3⟩
    · cases l with
      | L =>
        intro e st
        rw [hp_FL, mach_app, ihb.1, mach_one, C_FL, ← w_F, w_L]; rfl
      | F x y =>
        intro e st
        rw [hp_FF, mach_app, ihb.1, mach_app, ihl.2.2, mach_one, C_FF, ← w_F]; rfl
    · intro st
      rw [qe_F, mach_app, h3, mach_one, E_F, ← w_F, w_L]; rfl

theorem scan (d : List ℕ) (hd : ∀ a ∈ d, a < 4) (st : List Word) :
    baseFourScan (Nat.ofDigits 4 (d ++ [1])) st = mach d st := by
  induction d generalizing st with
  | nil => rw [baseFourScan]; simp [mach]
  | cons a d ih =>
    have ha : a < 4 := hd a (by simp)
    have hm : 0 < Nat.ofDigits 4 (d ++ [1]) := by
      rw [Nat.ofDigits_append]; simp
    have e : Nat.ofDigits 4 (a :: d ++ [1]) = a + 4 * Nat.ofDigits 4 (d ++ [1]) := by
      simp [Nat.ofDigits_cons]
    rw [baseFourScan, e, if_neg (by omega),
      show (a + 4 * Nat.ofDigits 4 (d ++ [1])) % 4 = a by omega,
      show (a + 4 * Nat.ofDigits 4 (d ++ [1])) / 4 = Nat.ofDigits 4 (d ++ [1]) by omega,
      ih (fun x hx => hd x (by simp [hx]))]
    rfl

theorem ofex (d : List ℕ) : Nat.ofDigits 2 (ex d ++ [1]) = Nat.ofDigits 4 (d ++ [1]) := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    show Nat.ofDigits 2 (a % 2 :: a / 2 :: (ex d ++ [1])) = Nat.ofDigits 4 (a :: (d ++ [1]))
    simp only [Nat.ofDigits_cons, ih]
    omega

theorem last1 (l b : T) : ∃ s, ex (hp (F l b)) = s ++ [1] := by
  cases l with
  | L => exact ⟨ex (hp b) ++ [0], by rw [hp_FL, ex_app]; simp [ex]⟩
  | F x y => exact ⟨ex (hp b) ++ ex (qd (F x y)) ++ [1], by rw [hp_FF, ex_app, ex_app]; simp [ex]⟩

theorem dg (t : T) : Nat.digits 2 (Nat.ofDigits 2 (ex (hp t))) = ex (hp t) := by
  apply Nat.digits_ofDigits 2 (by norm_num)
  · intro a ha
    exact rc_lt t a (by rw [(X t).1]; exact List.mem_cons_of_mem _ ha)
  · intro h
    cases t with
    | L => exact absurd rfl h
    | F l r =>
      obtain ⟨s, hs⟩ := last1 l r
      have : ∀ (l : List ℕ) (h : l ≠ []), l = s ++ [1] → l.getLast h ≠ 0 := by
        rintro l h rfl; simp
      exact this _ h hs

def mir : T → T
  | L => L
  | F l r => F (mir r) (mir l)

theorem refl (t : T) : ∀ st, (rc t).foldl reflectionStep st = w (mir t) :: st := by
  induction t with
  | L => intro st; show leaf :: st = w L :: st; rw [w_L]
  | F l r ihl ihr =>
    intro st
    show ((rc r ++ rc l) ++ [1]).foldl reflectionStep st = w (F (mir r) (mir l)) :: st
    rw [List.foldl_append, List.foldl_append, ihr, ihl, ← w_F]; rfl

theorem refl' (t : T) : (ex (hp t)).foldl reflectionStep [leaf] = [w (mir t)] := by
  have := refl t []
  rw [(X t).1] at this
  exact this

theorem half (t : T) : (w t).bits / 2 = Nat.ofDigits 2 (ex (hp t)) := by
  show Nat.ofDigits 2 (rc t) / 2 = _
  rw [(X t).1, Nat.ofDigits_cons]; simp

/-- The row of a tree. -/
def row (t : T) : ℕ := Nat.ofDigits 2 (rc t ++ [1])

theorem row_eq (t : T) :
    row t = 2 * (2 ^ (ex (hp t)).length + Nat.ofDigits 2 (ex (hp t))) := by
  rw [row, (X t).1, List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_append]
  simp; ring

theorem row_half (t : T) : row t / 2 = Nat.ofDigits 4 (hp t ++ [1]) := by
  rw [← ofex, row, (X t).1, List.cons_append, Nat.ofDigits_cons]; simp

def G (t : T) : T := mir (C t (F L L))

theorem step (t : T) : rowStep (row t) = row (G t) := by
  have h1 : baseFourScan (row t / 2) [fork leaf leaf] = [w (C t (F L L))] := by
    rw [row_half, scan _ (Qlt t).1, ← w_L, w_F]; exact (M t).1 (F L L) []
  unfold rowStep
  simp only [h1, List.headD_cons, half, dg, refl']
  rw [row_eq]; rfl

theorem rows (k : ℕ) : ∀ t, rowStep^[k] (row t) = row (G^[k] t) := by
  induction k with
  | zero => intro t; rfl
  | succ k ih => intro t; rw [Function.iterate_succ_apply, step, ih]; rfl

/-! The invariant. -/

def isF : T → Bool
  | L => false
  | F _ _ => true

def size : T → ℕ
  | L => 0
  | F l r => size l + size r + 1

def Ps (t : T) : T := mir (D t)
def K : T := F (F L (F L L)) L
def Sh (p : T) : T := F (F L L) (F (F p K) L)

theorem isF_C (t e : T) (h : isF e = true) : isF (C t e) = true := by
  cases t with
  | L => exact h
  | F l b => cases l <;> rfl

theorem isF_mir (t : T) : isF (mir t) = isF t := by cases t <;> rfl

theorem isF_G (t : T) : isF (G t) = true := by
  rw [G, isF_mir]; exact isF_C t _ rfl

theorem isF_Ps (t : T) (h : isF t = true) : isF (Ps t) = true := by
  cases t with
  | L => exact absurd h (by simp [isF])
  | F a b =>
    rw [Ps, isF_mir, D_F]
    exact isF_C a _ (by cases b <;> rfl)

theorem E_isF (t : T) (h : isF t = true) : E t = F L (D t) := by
  cases t with
  | L => exact absurd h (by simp [isF])
  | F a b => rfl

theorem G_F (l r : T) (h : isF l = true) : G (F l r) = F (G r) (Ps l) := by
  cases l with
  | L => exact absurd h (by simp [isF])
  | F a b => rfl

theorem four (l r : T) (h : isF l = true) :
    G (G (G (G (F l r)))) = F (G (Ps (G (Ps l)))) (Ps (G (Ps (G r)))) := by
  rw [G_F l r h, G_F _ _ (isF_G r), G_F _ _ (isF_G _), G_F _ _ (isF_G _)]

theorem left (p : T) (h : isF p = true) : G (Ps (G (Ps (Sh p)))) = Sh (G (G (Ps (Ps p)))) := by
  cases p with
  | L => exact absurd h (by simp [isF])
  | F a b =>
    have h2 : G (Ps (Sh (F a b))) =
        F L (F (F L L) (F (F (F (Ps (Ps (F a b))) L) (F L L)) (F L L))) := by
      show F L (F (F L L) (mir (F (F L L) (F (F L L) (E (Ps (F a b))))))) = _
      rw [E_isF _ (isF_Ps _ rfl)]; rfl
    rw [h2]; rfl

theorem size_mir (t : T) : size (mir t) = size t := by
  induction t with
  | L => rfl
  | F l r ihl ihr => show size (mir r) + size (mir l) + 1 = size l + size r + 1; omega

theorem sz (t : T) : (∀ e, size (C t e) = size t + size e) ∧ size (E t) = size t + 1 ∧
    size (D t) = size t := by
  induction t with
  | L => exact ⟨fun e => (Nat.zero_add _).symm, rfl, rfl⟩
  | F l b ihl ihb =>
    have h3 : size (D (F l b)) = size (F l b) := by
      rw [D_F, ihl.1, ihb.2.1]; show _ = size l + size b + 1; omega
    refine ⟨?_, ?_, h3⟩
    · cases l with
      | L =>
        intro e; rw [C_FL]
        show size (C b e) + size L + 1 = size L + size b + 1 + size e
        rw [ihb.1]; show _ + 0 + 1 = 0 + _ + 1 + _; omega
      | F x y =>
        intro e; rw [C_FF]
        show size (D (F x y)) + size (C b e) + 1 = size (F x y) + size b + 1 + size e
        rw [ihl.2.2, ihb.1]; omega
    · rw [E_F]; show size L + size (D (F l b)) + 1 = _; rw [h3]; show 0 + _ + 1 = _; omega

theorem size_G (t : T) : size (G t) = size t + 1 := by
  rw [G, size_mir, (sz t).1]; rfl

theorem size_Ps (t : T) : size (Ps t) = size t := by
  rw [Ps, size_mir, (sz t).2.2]

def Inv (k : ℕ) (t : T) : Prop := ∃ p q, isF p = true ∧ t = F (Sh p) q ∧ size q = k

theorem inv_step (k : ℕ) (t : T) (h : Inv k t) : Inv (k + 2) (G (G (G (G t)))) := by
  obtain ⟨p, q, hp, rfl, rfl⟩ := h
  refine ⟨G (G (Ps (Ps p))), Ps (G (Ps (G q))), isF_G _, ?_, ?_⟩
  · rw [four _ _ rfl, left p hp]
  · rw [size_Ps, size_G, size_Ps, size_G]

def S0 : T := F (F L L) L

def chk (k : ℕ) : T → Bool
  | F (F (F L L) (F (F p (F (F L (F L L)) L)) L)) q => isF p && size q == k
  | _ => false

theorem base : chk 330 (G^[660] S0) = true := by decide +kernel

theorem chk_inv (k : ℕ) (t : T) (h : chk k t = true) : Inv k t := by
  unfold chk at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, _, h.1, rfl, h.2⟩
  · exact absurd h (by simp)

theorem inv_all (m : ℕ) : Inv (330 + 2 * m) (G^[660 + 4 * m] S0) := by
  induction m with
  | zero => exact chk_inv _ _ base
  | succ m ih =>
    have e : 660 + 4 * (m + 1) = 4 + (660 + 4 * m) := by ring
    rw [e, Function.iterate_add_apply]
    exact inv_step _ _ ih

theorem len_rc (t : T) : (rc t).length = 2 * size t + 1 := by
  induction t with
  | L => rfl
  | F l r ihl ihr => simp only [rc, List.length_append, List.length_singleton, size, ihl, ihr]; omega

theorem bit (l1 l2 : List ℕ) (h : ∀ x ∈ l1, x < 2) :
    (Nat.ofDigits 2 (l1 ++ 1 :: l2)).testBit l1.length = true := by
  have hlt := Nat.ofDigits_lt_base_pow_length (b := 2) (by norm_num) h
  rw [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.testBit_eq_decide_div_mod_eq,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt]
  simp only [decide_eq_true_eq]
  omega

theorem row_S0 : row S0 = 56 := by decide

end A179831H3

open A179831H3 OMA.S_oeis_a179831 in
theorem OMA.solution : OMA.R_oeis_a179831_R1.H3 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = 165 + m := ⟨n - 165, by omega⟩
  obtain ⟨p, q, _, hq, hs⟩ := inv_all m
  have e4 : 4 * (165 + m) = 660 + 4 * m := by ring
  have el : rc (T.F (Sh p) q) ++ [1] =
      (rc q ++ [0, 0, 0, 0]) ++ 1 :: ([0, 1, 1] ++ rc p ++ [1, 1, 0, 0, 1, 1, 1, 1]) := by
    simp [rc, Sh, K]
  have hlen : (rc q ++ [0, 0, 0, 0]).length = 660 + 4 * m + 5 := by
    rw [List.length_append, len_rc, hs]; simp; omega
  show (rowStep^[4 * (165 + m)] 56).testBit (4 * (165 + m) + 5) = true
  rw [← row_S0, rows, e4, hq, row, el, ← hlen]
  apply bit
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact rc_lt q x h
  · simp at h; omega
