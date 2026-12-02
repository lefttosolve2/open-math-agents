import OMAStatements.S_oeis_a283405

/-!
The verified grid evaluator, stable axis strip, and moving edge triangle for
Rule 637 are adapted from @longling12's proof of A283407 (ed529779c).
A283405 assigns decimal place values to the same cells. From stage 31
the interior consists of ones, so subtracting ten times the previous
value leaves a constant and a correction from the four edge digits.
-/

namespace Rule637

open PowerSeries


def q0 (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 637 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


def q1 : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => q0 (q1 n)


def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (q1 n (i : ℤ) 0).toNat * 10 ^ (n - i)


section StripProof_S_oeis_a283405
open Rule637
open PowerSeries

-- 1. Basic symmetries and light-cone bound
lemma q2 (t : ℕ) : ∀ x y : ℤ, q1 t (-x) y = q1 t x y := by
  induction t with
  | zero => intro x y; simp only [q1, neg_eq_zero]
  | succ t ih =>
    intro x y
    change q0 (q1 t) (-x) y = q0 (q1 t) x y
    unfold q0
    have h1 : -x - 1 = -(x + 1) := by omega
    have h2 : -x + 1 = -(x - 1) := by omega
    rw [h1, h2, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    congr 1; omega

lemma q3 (t : ℕ) : ∀ x y : ℤ, q1 t x (-y) = q1 t x y := by
  induction t with
  | zero => intro x y; simp only [q1, neg_eq_zero]
  | succ t ih =>
    intro x y
    change q0 (q1 t) x (-y) = q0 (q1 t) x y
    unfold q0
    have h1 : -y - 1 = -(y + 1) := by omega
    have h2 : -y + 1 = -(y - 1) := by omega
    rw [h1, h2, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    congr 1; omega

lemma q4 (z : ℤ) : |z| - 1 ≤ |z - 1| ∧ |z| - 1 ≤ |z + 1| := by
  cases abs_cases z <;> cases abs_cases (z - 1) <;> cases abs_cases (z + 1) <;> omega

lemma q5 (x y : ℤ) (h : (0 : ℤ) < |x| + |y|) : q1 0 x y = false := by
  have hne : ¬(x = 0 ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp at h
  simp [q1, hne]

lemma q6 (t : ℕ) (ht : 1 ≤ t) :
    ∀ x y : ℤ, (t : ℤ) < |x| + |y| → q1 t x y = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro x y h
    change q0 (q1 t) x y = true
    unfold q0
    have hx := q4 x
    have hy := q4 y
    cases t with
    | zero =>
      rw [q5 x y (by omega), q5 (x - 1) y (by omega),
          q5 (x + 1) y (by omega), q5 x (y - 1) (by omega),
          q5 x (y + 1) (by omega)]
      decide
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      rw [ih hk x y (by omega), ih hk (x - 1) y (by omega), ih hk (x + 1) y (by omega),
          ih hk x (y - 1) (by omega), ih hk x (y + 1) (by omega)]
      decide

-- 2. O(1)-per-cell sliding-window grid evaluator
def q7 {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | b :: _, 0, _ => b
  | _ :: bs, i + 1, d => q7 bs i d

def q8 {α : Type} : ℕ → (ℕ → α) → List α
  | 0, _ => []
  | n + 1, f => f 0 :: q8 n (fun i => f (i + 1))

lemma q9 {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) :
    q7 (q8 n f) i d = if i < n then f i else d := by
  induction n generalizing f i with
  | zero => simp [q8, q7]
  | succ n ih =>
    cases i with
    | zero => simp [q8, q7]
    | succ i => simp only [q8, q7, ih, Nat.succ_lt_succ_iff]

lemma q10 {α β : Type} (f : α → β) (xs : List α) (i : ℕ) (da : α) (db : β)
    (hi : i < xs.length) :
    q7 (xs.map f) i db = f (q7 xs i da) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

lemma q11 {α : Type} (xs ys : List α) (i : ℕ) (d : α) :
    q7 (xs ++ ys) i d = if i < xs.length then q7 xs i d else q7 ys (i - xs.length) d := by
  induction xs generalizing i with
  | nil => simp [q7]
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.cons_append, q7, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub, ih]

lemma q12 {α : Type} (n i : ℕ) (v : α) :
    q7 (List.replicate n v) i v = v := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

lemma q13 {α : Type} (xs : List α) (i : ℕ) (d : α) (h : xs.length ≤ i) :
    q7 xs i d = d := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simp at h; omega)

lemma q14 {α : Type} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    q7 xs i d ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [q7]
    | succ i => exact List.mem_cons_of_mem x (ih i (by simp at hi; omega))

lemma q15 {α : Type} (xs : List α) (i : ℕ) (d1 d2 : α) (hi : i < xs.length) :
    q7 xs i d1 = q7 xs i d2 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

def q16 {α : Type} (v : α) (xs : List α) : List α :=
  v :: v :: (xs ++ [v, v])

lemma q17 {α : Type} (v : α) (xs : List α) : (q16 v xs).length = xs.length + 4 := by
  simp [q16]

lemma q18 {α : Type} (v : α) (xs : List α) (n i : ℕ) (h : xs.length = n) :
    q7 (q16 v xs) i v = if 2 ≤ i ∧ i < n + 2 then q7 xs (i - 2) v else v := by
  subst h
  cases i with
  | zero => simp [q16, q7]
  | succ i =>
    cases i with
    | zero => simp [q16, q7]
    | succ j =>
      simp only [q16, q7, q11]
      by_cases hj : j < xs.length
      · have hcond : 2 ≤ j + 1 + 1 ∧ j + 1 + 1 < xs.length + 2 := by omega
        simp [hj, hcond]
      · have hcond : ¬(2 ≤ j + 1 + 1 ∧ j + 1 + 1 < xs.length + 2) := by omega
        simp only [if_neg hj, if_neg hcond]
        rcases (show j - xs.length = 0 ∨ j - xs.length = 1 ∨ 2 ≤ j - xs.length by omega) with h0 | h1 | h2
        · rw [h0]; rfl
        · rw [h1]; rfl
        · exact q13 [v, v] (j - xs.length) v (by simp; omega)

def q19 : List Bool → List Bool → List Bool → List Bool
  | _ :: d :: ds, l :: c :: r :: cs, _ :: u :: us =>
      Nat.testBit 637 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) ::
        q19 (d :: ds) (c :: r :: cs) (u :: us)
  | _, _, _ => []

lemma q20 (r1 r2 r3 : List Bool) (n : ℕ)
    (h1 : r1.length = n + 2) (h2 : r2.length = n + 2) (h3 : r3.length = n + 2) :
    (q19 r1 r2 r3).length = n := by
  induction n generalizing r1 r2 r3 with
  | zero =>
    match r2 with
    | [_, _] => simp [q19]
    | [] | [_] | _ :: _ :: _ :: _ => simp at h2
  | succ n ih =>
    match r1, r2, r3 with
    | _ :: b1 :: cs1, _ :: b2 :: c2 :: cs2, _ :: b3 :: cs3 =>
      simp only [q19, List.length_cons]
      rw [ih (b1 :: cs1) (b2 :: c2 :: cs2) (b3 :: cs3)
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (by simp at h3 ⊢; omega)]
    | [], _, _ | [_], _, _ => simp at h1
    | _, [], _ | _, [_], _ | _, [_, _], _ => simp at h2
    | _, _, [] | _, _, [_] => simp at h3

lemma q21 (r1 r2 r3 : List Bool) (n i : ℕ) (d : Bool)
    (h1 : r1.length = n + 2) (h2 : r2.length = n + 2) (h3 : r3.length = n + 2) (hi : i < n) :
    q7 (q19 r1 r2 r3) i d =
      Nat.testBit 637 ((q7 r2 (i + 1) d).toNat + 2 *
        ((q7 r2 i d).toNat + (q7 r2 (i + 2) d).toNat +
         (q7 r1 (i + 1) d).toNat + (q7 r3 (i + 1) d).toNat)) := by
  induction i generalizing r1 r2 r3 n with
  | zero =>
    rcases n with _ | n
    · omega
    match r1, r2, r3 with
    | _ :: _ :: _, _ :: _ :: _ :: _, _ :: _ :: _ => rfl
    | [], _, _ | [_], _, _ => simp at h1
    | _, [], _ | _, [_], _ | _, [_, _], _ => simp at h2
    | _, _, [] | _, _, [_] => simp at h3
  | succ i ih =>
    rcases n with _ | n
    · omega
    match r1, r2, r3 with
    | _ :: b1 :: cs1, _ :: b2 :: c2 :: cs2, _ :: b3 :: cs3 =>
      simp only [q19, q7]
      exact ih (b1 :: cs1) (b2 :: c2 :: cs2) (b3 :: cs3) n
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (by simp at h3 ⊢; omega) (by omega)

def q22 : List (List Bool) → List (List Bool)
  | r1 :: r2 :: r3 :: rs => q19 r1 r2 r3 :: q22 (r2 :: r3 :: rs)
  | _ => []

lemma q23 (ps : List (List Bool)) (m w : ℕ)
    (hlen : ps.length = m + 2) (hrow : ∀ r ∈ ps, r.length = w + 2) :
    (q22 ps).length = m ∧ ∀ r ∈ q22 ps, r.length = w := by
  induction m generalizing ps with
  | zero =>
    match ps with
    | [_, _] => simp [q22]
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
  | succ m ih =>
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      have hr1 : r1.length = w + 2 := hrow r1 (by simp)
      have hr2 : r2.length = w + 2 := hrow r2 (by simp)
      have hr3 : r3.length = w + 2 := hrow r3 (by simp)
      have hsub := ih (r2 :: r3 :: rs) (by simp at hlen ⊢; omega)
        (fun r hr => hrow r (List.mem_cons_of_mem r1 hr))
      simp only [q22, List.length_cons, hsub.1, true_and, List.mem_cons]
      rintro r (rfl | hr)
      · exact q20 r1 r2 r3 w hr1 hr2 hr3
      · exact hsub.2 r hr
    | [] | [_] | [_, _] => simp at hlen

lemma q24 (ps : List (List Bool)) (m w iy ix : ℕ) (bg : Bool)
    (hlen : ps.length = m + 2) (hrow : ∀ r ∈ ps, r.length = w + 2)
    (hiy : iy < m) (hix : ix < w) :
    q7 (q7 (q22 ps) iy []) ix bg =
      Nat.testBit 637 ((q7 (q7 ps (iy + 1) []) (ix + 1) bg).toNat + 2 *
        ((q7 (q7 ps (iy + 1) []) ix bg).toNat +
         (q7 (q7 ps (iy + 1) []) (ix + 2) bg).toNat +
         (q7 (q7 ps iy []) (ix + 1) bg).toNat +
         (q7 (q7 ps (iy + 2) []) (ix + 1) bg).toNat)) := by
  induction iy generalizing ps m with
  | zero =>
    rcases m with _ | m
    · omega
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      simp only [q22, q7]
      exact q21 r1 r2 r3 w ix bg
        (hrow r1 (by simp)) (hrow r2 (by simp)) (hrow r3 (by simp)) hix
    | [] | [_] | [_, _] => simp at hlen
  | succ iy ih =>
    rcases m with _ | m
    · omega
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      simp only [q22, q7]
      exact ih (r2 :: r3 :: rs) m (by simp at hlen ⊢; omega)
        (fun r hr => hrow r (List.mem_cons_of_mem r1 hr)) (by omega)
    | [] | [_] | [_, _] => simp at hlen

def q25 (rows : List (List Bool)) (t : ℕ) (bg : Bool) (x y : ℤ) : Bool :=
  if -↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t then
    q7 (q7 rows (y + ↑t).toNat []) (x + ↑t).toNat bg
  else bg

lemma q26 (rows : List (List Bool)) (t : ℕ) (bg : Bool) (x y : ℤ)
    (h : ¬(-↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t)) :
    q25 rows t bg x y = bg :=
  if_neg h

def q27 (t : ℕ) (c : Bool × List (List Bool)) : Bool × List (List Bool) :=
  let bg := c.1
  let bg' := Nat.testBit 637 (bg.toNat + 2 * (bg.toNat + bg.toNat + bg.toNat + bg.toNat))
  let blank := List.replicate (2 * t + 5) bg
  let padded := q16 blank (c.2.map (q16 bg))
  (bg', q22 padded)

def q28 : ℕ → Bool × List (List Bool)
  | 0 => (false, [[true]])
  | t + 1 => q27 t (q28 t)

def q29 (t : ℕ) (c : Bool × List (List Bool)) : Prop :=
  c.2.length = 2 * t + 1 ∧ ∀ r ∈ c.2, r.length = 2 * t + 1

lemma q30 (t : ℕ) (c : Bool × List (List Bool)) (hwf : q29 t c) :
    let blank := List.replicate (2 * t + 5) c.1
    let padded := q16 blank (c.2.map (q16 c.1))
    padded.length = (2 * (t + 1) + 1) + 2 ∧
      ∀ r ∈ padded, r.length = (2 * (t + 1) + 1) + 2 := by
  dsimp only
  refine ⟨by rw [q17, List.length_map, hwf.1]; omega, ?_⟩
  intro r hr
  simp only [q16, List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with rfl | rfl | ⟨⟨row, hmem, rfl⟩ | hr2⟩
  · simp; omega
  · simp; omega
  · simp [hwf.2 row hmem]; omega
  · simp only [List.not_mem_nil, or_false] at hr2
    rcases hr2 with rfl | rfl <;> (simp; omega)

lemma q31 (t : ℕ) : q29 t (q28 t) := by
  induction t with
  | zero => simp [q29, q28]
  | succ t ih =>
    unfold q29 q28 q27
    dsimp only
    have hp := q30 t (q28 t) ih
    exact q23 _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) hp.1 hp.2

lemma q32 (t : ℕ) (c : Bool × List (List Bool)) (hwf : q29 t c) (ky kx : ℕ) :
    q7 (q7 (q16 (List.replicate (2 * t + 5) c.1) (c.2.map (q16 c.1))) ky []) kx c.1 =
      q25 c.2 t c.1 ((kx : ℤ) - ↑t - 2) ((ky : ℤ) - ↑t - 2) := by
  set blank := List.replicate (2 * t + 5) c.1
  have hmap_len : (c.2.map (q16 c.1)).length = 2 * t + 1 := by simp [hwf.1]
  have hp_len : (q16 blank (c.2.map (q16 c.1))).length = 2 * t + 5 := by
    rw [q17, hmap_len]
  have hswap : q7 (q7 (q16 blank (c.2.map (q16 c.1))) ky []) kx c.1 =
      q7 (q7 (q16 blank (c.2.map (q16 c.1))) ky blank) kx c.1 := by
    by_cases hky : ky < 2 * t + 5
    · rw [q15 _ ky [] blank (by omega)]
    · rw [q13 _ ky [] (by omega), q13 _ ky blank (by omega),
          q12]
      rfl
  rw [hswap, q18 blank (c.2.map (q16 c.1)) (2 * t + 1) ky hmap_len]
  by_cases hky : 2 ≤ ky ∧ ky < (2 * t + 1) + 2
  · rw [if_pos hky, q10 (q16 c.1) c.2 (ky - 2) [] blank (by rw [hwf.1]; omega)]
    have hrow_len : (q7 c.2 (ky - 2) []).length = 2 * t + 1 :=
      hwf.2 _ (q14 c.2 (ky - 2) [] (by rw [hwf.1]; omega))
    rw [q18 c.1 _ (2 * t + 1) kx hrow_len]
    unfold q25
    by_cases hkx : 2 ≤ kx ∧ kx < (2 * t + 1) + 2
    · have hbox : -(t : ℤ) ≤ (kx : ℤ) - ↑t - 2 ∧ (kx : ℤ) - ↑t - 2 ≤ ↑t ∧
          -(t : ℤ) ≤ (ky : ℤ) - ↑t - 2 ∧ (ky : ℤ) - ↑t - 2 ≤ ↑t := by omega
      rw [if_pos hkx, if_pos hbox]
      have ey : ((ky : ℤ) - ↑t - 2 + ↑t).toNat = ky - 2 := by omega
      have ex : ((kx : ℤ) - ↑t - 2 + ↑t).toNat = kx - 2 := by omega
      rw [ey, ex]
    · have hbox : ¬(-(t : ℤ) ≤ (kx : ℤ) - ↑t - 2 ∧ (kx : ℤ) - ↑t - 2 ≤ ↑t ∧
          -(t : ℤ) ≤ (ky : ℤ) - ↑t - 2 ∧ (ky : ℤ) - ↑t - 2 ≤ ↑t) := by omega
      rw [if_neg hkx, if_neg hbox]
  · rw [if_neg hky, q12]
    unfold q25
    have hbox : ¬(-(t : ℤ) ≤ (kx : ℤ) - ↑t - 2 ∧ (kx : ℤ) - ↑t - 2 ≤ ↑t ∧
        -(t : ℤ) ≤ (ky : ℤ) - ↑t - 2 ∧ (ky : ℤ) - ↑t - 2 ≤ ↑t) := by omega
    rw [if_neg hbox]

lemma q33 (t : ℕ) : q1 t = q25 (q28 t).2 t (q28 t).1 := by
  induction t with
  | zero =>
    funext x y
    simp only [q1, q28, q25, Nat.cast_zero, neg_zero, add_zero]
    by_cases h : 0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by omega, by omega⟩
      simp [q7]
    · have hxy : ¬(x = 0 ∧ y = 0) := by omega
      simp [h, hxy]
  | succ t ih =>
    funext x y
    change q0 (q1 t) x y = q25 (q27 t (q28 t)).2 (t + 1) (q27 t (q28 t)).1 x y
    rw [ih]
    have hwf := q31 t
    have hp := q30 t (q28 t) hwf
    have hsg := q23 _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) hp.1 hp.2
    by_cases h : -↑(t + 1) ≤ x ∧ x ≤ ↑(t + 1) ∧ -↑(t + 1) ≤ y ∧ y ≤ ↑(t + 1)
    · unfold q25 q27
      rw [if_pos h]
      dsimp only
      set iy := (y + ↑(t + 1)).toNat
      set ix := (x + ↑(t + 1)).toNat
      have hrow_len : (q7 (q22 (q16 (List.replicate (2 * t + 5) (q28 t).1)
          ((q28 t).2.map (q16 (q28 t).1)))) iy []).length = 2 * (t + 1) + 1 :=
        hsg.2 _ (q14 _ iy [] (by rw [hsg.1]; omega))
      rw [q15 _ ix _ (q28 t).1 (by rw [hrow_len]; omega)]
      rw [q24 _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) iy ix (q28 t).1
        hp.1 hp.2 (by omega) (by omega)]
      rw [q32 t (q28 t) hwf (iy + 1) (ix + 1),
          q32 t (q28 t) hwf (iy + 1) ix,
          q32 t (q28 t) hwf (iy + 1) (ix + 2),
          q32 t (q28 t) hwf iy (ix + 1),
          q32 t (q28 t) hwf (iy + 2) (ix + 1)]
      unfold q0
      have cx : ((ix + 1 : ℕ) : ℤ) - ↑t - 2 = x := by omega
      have cy : ((iy + 1 : ℕ) : ℤ) - ↑t - 2 = y := by omega
      have lx : (ix : ℤ) - ↑t - 2 = x - 1 := by omega
      have rx : ((ix + 2 : ℕ) : ℤ) - ↑t - 2 = x + 1 := by omega
      have dy : (iy : ℤ) - ↑t - 2 = y - 1 := by omega
      have uy : ((iy + 2 : ℕ) : ℤ) - ↑t - 2 = y + 1 := by omega
      rw [cx, cy, lx, rx, dy, uy]
      rfl
    · rw [q26 _ _ _ _ _ h]
      unfold q0 q27
      dsimp only
      rw [q26 _ _ _ x y (by omega),
          q26 _ _ _ (x - 1) y (by omega),
          q26 _ _ _ (x + 1) y (by omega),
          q26 _ _ _ x (y - 1) (by omega),
          q26 _ _ _ x (y + 1) (by omega)]

def q34 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => q34 f k + f k

lemma q35 (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) = q34 f k := by
  induction k with
  | zero => simp [q34]
  | succ k ih => rw [Finset.sum_range_succ, ih, q34]

def q36 (t : ℕ) (c : Bool × List (List Bool)) : ℕ :=
  q34 (fun i => (q25 c.2 t c.1 (i : ℤ) 0).toNat * 10 ^ (t - i)) (t + 1)

lemma q37 (t : ℕ) : a t = q36 t (q28 t) := by
  unfold a q36
  rw [q33, q35]

def q38 : ℕ → Bool × List (List Bool) → List ℕ → Bool
  | _, _, [] => true
  | t, c, v :: vs => (q36 t c == v) && q38 (t + 1) (q27 t c) vs

lemma q39 (t : ℕ) (vals : List ℕ) (h : q38 t (q28 t) vals = true) :
    ∀ i, i < vals.length → a (t + i) = q7 vals i 0 := by
  induction vals generalizing t with
  | nil => intro i hi; simp at hi
  | cons v vs ih =>
    simp only [q38, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.add_zero, q7]
      rw [q37]; exact h.1
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [q7]
      have hj := ih (t + 1) h.2 j hi
      have ht : t + (j + 1) = t + 1 + j := by omega
      rw [ht]; exact hj

def q40 : List ℕ :=
  [1, 1, 1,
   1101, 10001, 11101,
   110001, 1111101, 1110001,
   1101111101, 10001110001, 11111111101,
   111111110001, 1111111111101, 11111111110001,
   111111111111101, 1111111111110001, 11111111111111101,
   111111111111110001, 1111111111111111101, 11111111111111110001,
   111111111111111111101, 1111111111111111110001, 11111111111111111111101,
   111111111111111111110001, 1111111111111111111111101, 11111111111111111111110001,
   111111111111111111111111101, 1111111111111111111111110001, 11111111111111111111111111101,
   11111111111111111111111110001, 11111111111111111111111111111101, 111111111111111111111111111110001,
   1111111111111111111111111111111101]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q41 : q38 0 (q28 0) q40 = true := by decide

lemma q42 (n : ℕ) (hn : n ≤ 33) : a n = q7 q40 n 0 := by
  have h := q39 0 q40 q41 n (by change n < 34; omega)
  simpa using h

-- 3. Moving right-front triangle T_5
def q43 (tr : List (List Bool)) (dx y : ℤ) : Bool :=
  if 0 ≤ dx ∧ dx ≤ 5 ∧ -dx ≤ y ∧ y ≤ dx then
    q7 (q7 tr dx.toNat []) (y + dx).toNat true
  else true

def q44 (t : ℕ) (tr : List (List Bool)) : Prop :=
  ∀ dx y : ℤ, 0 ≤ dx ∧ dx ≤ 5 ∧ -dx ≤ y ∧ y ≤ dx →
    q1 t ((t : ℤ) - dx) y = q43 tr dx y

lemma q45 (t : ℕ) (ht : 5 ≤ t) (tr : List (List Bool)) (hm : q44 t tr)
    (dx' y' : ℤ) (hdx : dx' ≤ 5) :
    q1 t ((t : ℤ) - dx') y' = q43 tr dx' y' := by
  by_cases hin : 0 ≤ dx' ∧ dx' ≤ 5 ∧ -dx' ≤ y' ∧ y' ≤ dx'
  · exact hm dx' y' hin
  · unfold q43
    rw [if_neg hin]
    apply q6 t (by omega)
    cases abs_cases ((t : ℤ) - dx') <;> cases abs_cases y' <;> omega

def q46 (tr : List (List Bool)) : List (List Bool) :=
  q8 (5 + 1) fun idx =>
    let dx : ℤ := idx
    q8 (2 * idx + 1) fun iy =>
      let y : ℤ := (iy : ℤ) - dx
      let c := q43 tr (dx - 1) y
      let l := q43 tr dx y
      let r := q43 tr (dx - 2) y
      let d := q43 tr (dx - 1) (y - 1)
      let u := q43 tr (dx - 1) (y + 1)
      Nat.testBit 637 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q47 (t : ℕ) (ht : 5 ≤ t) (tr : List (List Bool)) (hm : q44 t tr) :
    q44 (t + 1) (q46 tr) := by
  intro dx y h
  change q0 (q1 t) (((t + 1 : ℕ) : ℤ) - dx) y = q43 (q46 tr) dx y
  unfold q43 q46
  rw [if_pos h]
  rw [q9, if_pos (by omega : dx.toNat < 5 + 1)]
  rw [q9, if_pos (by omega : (y + dx).toNat < 2 * dx.toNat + 1)]
  have hdx : ((dx.toNat : ℕ) : ℤ) = dx := by omega
  have hy : (((y + dx).toNat : ℕ) : ℤ) - dx = y := by omega
  simp only [hdx, hy]
  unfold q0
  have el : ((t + 1 : ℕ) : ℤ) - dx - 1 = (t : ℤ) - dx := by omega
  have er : ((t + 1 : ℕ) : ℤ) - dx + 1 = (t : ℤ) - (dx - 2) := by omega
  have ec : ((t + 1 : ℕ) : ℤ) - dx = (t : ℤ) - (dx - 1) := by omega
  rw [el, er, ec,
      q45 t ht tr hm (dx - 1) y (by omega),
      q45 t ht tr hm dx y (by omega),
      q45 t ht tr hm (dx - 2) y (by omega),
      q45 t ht tr hm (dx - 1) (y - 1) (by omega),
      q45 t ht tr hm (dx - 1) (y + 1) (by omega)]

def q48 : List (List Bool) := [[true], [true, false, true], [true, true, true, true, true], [true, false, true, true, true, false, true], [true, true, true, true, true, true, true, true, true], [true, false, true, true, true, true, true, true, true, false, true]]

def q49 : ℕ → List (List Bool)
  | 0 => q48
  | k + 1 => q46 (q49 k)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q50 : q49 8 = q48 := by decide

lemma q51 (k : ℕ) : q49 (k + 8) = q49 k := by
  induction k with
  | zero => simpa [q49] using q50
  | succ k ih =>
    have heq : k + 1 + 8 = (k + 8) + 1 := by omega
    rw [heq, q49, ih, ← q49]

lemma q52 (k : ℕ) : q49 k = q49 (k % 8) := by
  have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  conv_lhs => rw [hdiv]
  generalize k / 8 = q
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : 8 * (q + 1) + k % 8 = (8 * q + k % 8) + 8 := by ring
    rw [heq, q51, ih]

-- 4. Self-preserving interior strip
def q53 : Bool :=
  let c := q28 31
  (List.range (5 + 1)).all (fun idx =>
    (List.range (2 * idx + 1)).all (fun iy =>
      q25 c.2 31 c.1 ((31 : ℤ) - idx) ((iy : ℤ) - idx) ==
        q43 q48 idx ((iy : ℤ) - idx))) &&
  (List.range (55)).all (fun ix =>
    q25 c.2 31 c.1 ((ix : ℤ) - 27) 0 == true)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q54 : q53 = true := by decide

lemma q55 : q44 31 q48 := by
  have hc := q54
  unfold q53 at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  intro dx y h
  rw [q33 31]
  have h1 := hc.1 dx.toNat (by omega) (y + dx).toNat (by omega)
  have edx : ((dx.toNat : ℕ) : ℤ) = dx := by omega
  have ey : (((y + dx).toNat : ℕ) : ℤ) - dx = y := by omega
  rw [edx, ey] at h1
  exact h1

lemma q56 (k : ℕ) : q44 (31 + k) (q49 k) := by
  induction k with
  | zero => simpa [q49] using q55
  | succ k ih =>
    have heq : 31 + (k + 1) = (31 + k) + 1 := by omega
    rw [heq]
    exact q47 (31 + k) (by omega) (q49 k) ih

lemma q57 (t : ℕ) (x : ℤ)
    (hl : q1 t (x - 1) 0 = true) (hc : q1 t x 0 = true) (hr : q1 t (x + 1) 0 = true) :
    q1 (t + 1) x 0 = true := by
  change q0 (q1 t) x 0 = true
  unfold q0
  have hd : q1 t x (0 - 1) = q1 t x 1 := by
    have : (0 : ℤ) - 1 = -(1 : ℤ) := by omega
    rw [this, q3]
  have hu : (0 : ℤ) + 1 = 1 := by omega
  rw [hc, hl, hr, hd, hu]
  cases q1 t x 1 <;> decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q58 : ∀ r ∈ List.range 8,
    q43 (q49 r) 4 0 = true ∧ q43 (q49 r) 5 0 = true := by decide

lemma q59 (t : ℕ) (ht : 31 ≤ t) :
    ∀ x : ℤ, |x| ≤ (t : ℤ) - 4 → q1 t x 0 = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 31 + k := ⟨t - 31, by omega⟩
  induction k with
  | zero =>
    have hc := q54
    unfold q53 at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    intro x hx
    rw [Nat.add_zero, q33 31]
    have hix : (x + 27).toNat < 55 := by
      cases abs_cases x <;> omega
    have h2 := hc.2 (x + 27).toNat hix
    have ex : (((x + 27).toNat : ℕ) : ℤ) - 27 = x := by
      cases abs_cases x <;> omega
    rw [ex] at h2
    exact h2
  | succ k ih =>
    intro x hx
    have ihk := ih (by omega)
    by_cases hin : |x| ≤ ((31 + k : ℕ) : ℤ) - 4 - 1
    · have heq : 31 + (k + 1) = (31 + k) + 1 := by omega
      rw [heq]
      apply q57 (31 + k) x
      · exact ihk (x - 1) (by cases abs_cases x <;> cases abs_cases (x - 1) <;> omega)
      · exact ihk x (by omega)
      · exact ihk (x + 1) (by cases abs_cases x <;> cases abs_cases (x + 1) <;> omega)
    · have hwlog : ∀ u : ℤ, 0 ≤ u →
          (u = ((31 + (k + 1) : ℕ) : ℤ) - 5 ∨ u = ((31 + (k + 1) : ℕ) : ℤ) - 4) →
          q1 (31 + (k + 1)) u 0 = true := by
        intro u _ hcases
        have hm := q56 (k + 1)
        rw [q52] at hm
        have hf := q58 ((k + 1) % 8) (by rw [List.mem_range]; exact Nat.mod_lt _ (by decide))
        rcases hcases with rfl | rfl
        · rw [hm 5 0 (by omega)]; exact hf.2
        · rw [hm 4 0 (by omega)]; exact hf.1
      by_cases hnn : 0 ≤ x
      · exact hwlog x hnn (by rw [abs_of_nonneg hnn] at hx hin; omega)
      · rw [← q2 (31 + (k + 1)) x 0]
        exact hwlog (-x) (by omega) (by cases abs_cases x <;> omega)

-- 5. Telescopic difference, recurrence, and generating function
def q60 (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 4,
    ((q43 (q49 r) ((4 - 1 - j : ℕ) : ℤ) 0).toNat : ℤ) * 10 ^ (4 - 1 - j)

lemma q61 (n : ℕ) (hn : 31 ≤ n) :
    (a n : ℤ) = (∑ i ∈ Finset.range (n + 1 - 4), (10 : ℤ) ^ (n - i)) +
      q60 ((n - 31) % 8) := by
  unfold a q60
  rw [Nat.cast_sum]
  have hsplit : n + 1 = (n + 1 - 4) + 4 := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hs : q1 n (i : ℤ) 0 = true :=
      q59 n hn (i : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg i)]; omega)
    simp [hs]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n - (n + 1 - 4 + j) = 4 - 1 - j := by omega
    have hx : ((n + 1 - 4 + j : ℕ) : ℤ) = (n : ℤ) - ((4 - 1 - j : ℕ) : ℤ) := by omega
    have hm := q56 (n - 31)
    have htn : 31 + (n - 31) = n := by omega
    rw [htn, q52] at hm
    have htri := hm ((4 - 1 - j : ℕ) : ℤ) 0 (by omega)
    rw [hsub, hx, htri]
    push_cast
    rfl

def q62 (n : ℕ) : ℤ := (a n : ℤ) - 10 * a (n - 1)

lemma q63 (n : ℕ) (hn : 32 ≤ n) :
    q62 n = (10 : ℤ) ^ 4 + q60 ((n - 31) % 8) -
      10 * q60 ((n - 1 - 31) % 8) := by
  unfold q62
  rw [q61 n (by omega), q61 (n - 1) (by omega)]
  have hlen1 : n + 1 - 4 = (n - 4) + 1 := by omega
  have hlen2 : n - 1 + 1 - 4 = n - 4 := by omega
  rw [hlen1, hlen2, Finset.sum_range_succ]
  have hlast : n - (n - 4) = 4 := by omega
  have hgeom : (10 : ℤ) * (∑ i ∈ Finset.range (n - 4), (10 : ℤ) ^ (n - 1 - i)) =
      ∑ i ∈ Finset.range (n - 4), (10 : ℤ) ^ (n - i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hp : (10 : ℤ) ^ (n - i) = (10 : ℤ) ^ 1 * (10 : ℤ) ^ (n - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hp, pow_one]
  rw [hlast]
  linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q64 : ∀ r0 ∈ List.range 8,
    q60 ((r0 + 3) % 8) - 10 * q60 ((r0 + 2) % 8) =
    q60 ((r0 + 1) % 8) - 10 * q60 r0 := by decide

lemma q65 (n : ℕ) (hn : 34 ≤ n) : q62 n = q62 (n - 2) := by
  rw [q63 n (by omega), q63 (n - 2) (by omega)]
  have e1 : (n - 31) % 8 = ((n - 2 - 1 - 31) % 8 + 3) % 8 := by omega
  have e2 : (n - 1 - 31) % 8 = ((n - 2 - 1 - 31) % 8 + 2) % 8 := by omega
  have e3 : (n - 2 - 31) % 8 = ((n - 2 - 1 - 31) % 8 + 1) % 8 := by omega
  have hr_lt : (n - 2 - 1 - 31) % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize (n - 2 - 1 - 31) % 8 = r at e1 e2 e3 hr_lt ⊢
  rw [e1, e2, e3]
  have hp := q64 r (by rw [List.mem_range]; exact hr_lt)
  generalize q60 = tv at hp ⊢
  linarith

lemma q66 (n : ℕ) (hn : 33 < n) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  have h := q65 n hn
  unfold q62 at h
  rw [show n - 2 - 1 = n - 3 by omega] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma q67 :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) * (X + 1) * (10 * X - 1)) =
      C (-11000000000000000000000000000000 : ℚ) * X ^ 33
      + C (100000000000000000000000000000 : ℚ) * X ^ 32
      + C (11000000000000000000000000000000 : ℚ) * X ^ 31
      + C (-100000000000000000000000000000 : ℚ) * X ^ 30
      + C (88900000000 : ℚ) * X ^ 13
      + C (1010000000 : ℚ) * X ^ 12
      + C (-89990000000 : ℚ) * X ^ 11
      + C (-1000000000 : ℚ) * X ^ 10
      + C (1090000000 : ℚ) * X ^ 9
      + C (-10000000 : ℚ) * X ^ 8
      + C (100000 : ℚ) * X ^ 7
      + C (-90000 : ℚ) * X ^ 5
      + C (-1000 : ℚ) * X ^ 4
      + C (1100 : ℚ) * X ^ 3
      + C (-10 : ℚ) * X ^ 2
      + C (-9 : ℚ) * X ^ 1 + 1 := by
  let s := PowerSeries.mk (fun n => (a n : ℚ))
  have hring : s * ((X - 1) * (X + 1) * (10 * X - 1)) =
      C (1 : ℚ) * (s * X ^ 0) + C (-10 : ℚ) * (s * X ^ 1) + C (-1 : ℚ) * (s * X ^ 2) + C (10 : ℚ) * (s * X ^ 3) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hring]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, coeff_one, s, coeff_mk]
  by_cases hn : n ≤ 33
  · simp only [q42 _ hn, q42 (n-0) (by omega : n-0≤33),
      q42 (n-1) (by omega : n-1≤33), q42 (n-2) (by omega : n-2≤33),
      q42 (n-3) (by omega : n-3≤33)]
    interval_cases n <;> decide +kernel
  · have hrec : (a n : ℚ) = 10 * a (n-1) + a (n-2) - 10 * a (n-3) := by
      exact_mod_cast q66 n (by omega)
    simp only [if_neg (show n ≠ 33 by omega), if_neg (show n ≠ 32 by omega), if_neg (show n ≠ 31 by omega), if_neg (show n ≠ 30 by omega), if_neg (show n ≠ 13 by omega), if_neg (show n ≠ 12 by omega), if_neg (show n ≠ 11 by omega), if_neg (show n ≠ 10 by omega), if_neg (show n ≠ 9 by omega), if_neg (show n ≠ 8 by omega), if_neg (show n ≠ 7 by omega), if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 0 by omega), if_pos (show 0 ≤ n by omega), if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), Nat.sub_zero, mul_zero, add_zero]
    linarith

end StripProof_S_oeis_a283405
lemma q68 (n : ℕ) (x y : ℤ) : OMA.S_oeis_a283405.cell 637 n x y = q1 n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [OMA.S_oeis_a283405.cell, q1, q0, ih]
    congr 1
    omega

lemma q69 (n : ℕ) : OMA.S_oeis_a283405.a n = (a n : ℤ) := by
  unfold OMA.S_oeis_a283405.a a
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [q68]
  split <;> rename_i h
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]


end Rule637

open Rule637

theorem OMA.solution : type_of% @OMA.S_oeis_a283405.main := by
  simp only [q69, Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · intro n hn
    exact_mod_cast q66 n hn
  · rw [q67]
    simp only [map_neg, map_ofNat, pow_one]
    ring
