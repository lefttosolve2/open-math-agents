import OMAStatements.S_oeis_a244475
import Mathlib

namespace A244475W
open Nat

/-- Stern's diatomic series. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if h : (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
decreasing_by all_goals omega

def rowValues (n : ℕ) : Finset ℕ := (Finset.Icc (2 ^ n) (2 ^ (n + 1))).image stern

theorem s_zero : stern 0 = 0 := by rw [stern.eq_1]
theorem s_one : stern 1 = 1 := by rw [stern.eq_2]

theorem s_even (m : ℕ) : stern (2 * m) = stern m := by
  rcases m with _ | m
  · simp [s_zero]
  · rw [show 2 * (m + 1) = 2 * m + 2 by ring, stern.eq_3]
    rw [dif_pos (by omega)]
    congr 1
    omega

theorem s_odd (m : ℕ) : stern (2 * m + 1) = stern m + stern (m + 1) := by
  rcases m with _ | m
  · simp [s_zero, s_one]
  · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, stern.eq_3]
    rw [dif_neg (by omega)]
    congr 2 <;> omega

theorem s_two : stern 2 = 1 := by
  have := s_even 1
  simpa [s_one] using this

/-- Descendant sums of a pair in the Stern pair tree. -/
def R : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, a, b, v => v = a + b
  | j + 1, a, b, v => R j a (a + b) v ∨ R j (a + b) b v

theorem R_zero (a b v : ℕ) : R 0 a b v ↔ v = a + b := Iff.rfl
theorem R_succ (j a b v : ℕ) : R (j + 1) a b v ↔ R j a (a + b) v ∨ R j (a + b) b v := Iff.rfl

theorem R_symm (j : ℕ) : ∀ a b v, R j a b v → R j b a v := by
  induction j with
  | zero => intro a b v h; rw [R_zero] at *; omega
  | succ j ih =>
    intro a b v h
    rw [R_succ] at *
    rcases h with h | h
    · right; have := ih _ _ _ h; rwa [add_comm] at this
    · left; have := ih _ _ _ h; rwa [add_comm] at this

theorem link (j : ℕ) : ∀ m t, t < 2 ^ j →
    R j (stern m) (stern (m + 1)) (stern (2 ^ j * m + t) + stern (2 ^ j * m + t + 1)) := by
  induction j with
  | zero =>
    intro m t ht
    have : t = 0 := by simpa using ht
    subst this
    simp [R_zero]
  | succ j ih =>
    intro m t ht
    rw [R_succ]
    by_cases h : t < 2 ^ j
    · left
      have := ih (2 * m) t h
      rw [s_even, s_odd] at this
      rw [show 2 ^ (j + 1) * m = 2 ^ j * (2 * m) by ring]
      exact this
    · right
      have h2 : t - 2 ^ j < 2 ^ j := by rw [pow_succ] at ht; omega
      have := ih (2 * m + 1) (t - 2 ^ j) h2
      rw [s_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, s_even] at this
      have e : 2 ^ j * (2 * m + 1) + (t - 2 ^ j) = 2 ^ (j + 1) * m + t := by
        rw [pow_succ]; push Not at h
        zify [h]; ring
      rw [e] at this
      exact this

theorem link_inv (j : ℕ) : ∀ m v, R j (stern m) (stern (m + 1)) v →
    ∃ t < 2 ^ j, stern (2 ^ j * m + t) + stern (2 ^ j * m + t + 1) = v := by
  induction j with
  | zero =>
    intro m v h
    rw [R_zero] at h
    exact ⟨0, by simp, by simp [h]⟩
  | succ j ih =>
    intro m v h
    rw [R_succ] at h
    rcases h with h | h
    · rw [← s_odd, ← s_even m] at h
      obtain ⟨t, ht, e⟩ := ih (2 * m) v h
      refine ⟨t, by rw [pow_succ]; omega, ?_⟩
      rw [show 2 ^ (j + 1) * m = 2 ^ j * (2 * m) by ring]
      exact e
    · rw [← s_odd, ← s_even (m + 1), show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at h
      obtain ⟨t, ht, e⟩ := ih (2 * m + 1) v h
      refine ⟨2 ^ j + t, by rw [pow_succ]; omega, ?_⟩
      rw [show 2 ^ (j + 1) * m + (2 ^ j + t) = 2 ^ j * (2 * m + 1) + t by ring]
      exact e

theorem mem_row_succ (n v : ℕ) : v ∈ rowValues (n + 1) ↔ R n 1 1 v ∨ v ∈ rowValues n := by
  unfold rowValues
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    rcases Nat.even_or_odd' u with ⟨w, rfl | rfl⟩
    · right
      refine ⟨w, ⟨?_, ?_⟩, (s_even w).symm⟩
      · rw [pow_succ] at h1; omega
      · rw [pow_succ] at h2; omega
    · left
      have hw1 : 2 ^ n ≤ w := by rw [pow_succ] at h1; omega
      have hw2 : w - 2 ^ n < 2 ^ n := by rw [pow_succ, pow_succ] at h2; rw [pow_succ] at h1; omega
      have := link n 1 (w - 2 ^ n) hw2
      rw [s_one, s_two] at this
      rw [s_odd]
      have e : 2 ^ n * 1 + (w - 2 ^ n) = w := by omega
      rw [e] at this
      exact this
  · rintro (h | ⟨w, ⟨h1, h2⟩, rfl⟩)
    · have h' : R n (stern 1) (stern (1 + 1)) v := by
        rw [s_one, show (1:ℕ) + 1 = 2 from rfl, s_two]; exact h
      obtain ⟨t, ht, e⟩ := link_inv n 1 v h'
      refine ⟨2 * (2 ^ n * 1 + t) + 1, ⟨?_, ?_⟩, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ, pow_succ]; omega
      · rw [s_odd]; exact e
    · refine ⟨2 * w, ⟨?_, ?_⟩, s_even w⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega

theorem mem_row_zero (v : ℕ) : v ∈ rowValues 0 ↔ v = 1 := by
  unfold rowValues
  simp only [Finset.mem_image, Finset.mem_Icc, pow_zero, zero_add, pow_one]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    interval_cases u
    · exact s_one
    · exact s_two
  · rintro rfl; exact ⟨1, by norm_num, s_one⟩

def Phi (j x y : ℕ) : ℕ := fib (j + 2) * x + fib (j + 1) * y

theorem Phi_def (j x y : ℕ) : Phi j x y = fib (j + 2) * x + fib (j + 1) * y := rfl

theorem Phi_succ (j x y : ℕ) : Phi (j + 1) x y = Phi j (x + y) x := by
  unfold Phi
  rw [show j + 1 + 2 = (j + 1) + 2 by ring, fib_add_two, show j + 1 + 1 = j + 2 by ring]
  ring

theorem R_bound (j : ℕ) : ∀ x y v, y ≤ x → R j x y v → v ≤ Phi j x y := by
  induction j with
  | zero => intro x y v _ h; rw [R_zero] at h; simp [Phi, h]
  | succ j ih =>
    intro x y v hxy h
    rw [R_succ] at h
    rw [Phi_succ]
    rcases h with h | h
    · exact ih _ _ _ (by omega) (R_symm _ _ _ _ h)
    · have := ih _ _ _ (by omega) h
      unfold Phi at *
      have : fib (j + 1) * y ≤ fib (j + 1) * x := Nat.mul_le_mul_left _ hxy
      omega

theorem R_allB (j : ℕ) : ∀ x y, R j x y (Phi j x y) := by
  induction j with
  | zero => intro x y; simp [R_zero, Phi]
  | succ j ih =>
    intro x y
    rw [R_succ, Phi_succ]
    left
    exact R_symm _ _ _ _ (ih _ _)

def bp : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, y => (x, y)
  | k + 1, x, y => bp k (x + y) x

theorem peel (j : ℕ) : ∀ x y v, R j x y v → v = Phi j x y ∨
    ∃ k r, k + 1 + r = j ∧ R r ((bp k x y).1 + (bp k x y).2) (bp k x y).2 v := by
  induction j with
  | zero => intro x y v h; left; rw [R_zero] at h; simp [Phi, h]
  | succ j ih =>
    intro x y v h
    rw [R_succ] at h
    rcases h with h | h
    · rcases ih _ _ _ (R_symm _ _ _ _ h) with e | ⟨k, r, hk, hr⟩
      · left; rw [Phi_succ]; exact e
      · right; exact ⟨k + 1, r, by omega, by simpa [bp] using hr⟩
    · right; exact ⟨0, j, by omega, by simpa [bp] using h⟩

theorem sPath (k : ℕ) : ∀ r x y v, R r ((bp k x y).1 + (bp k x y).2) (bp k x y).2 v →
    R (k + 1 + r) x y v := by
  induction k with
  | zero => intro r x y v h; rw [show 0 + 1 + r = r + 1 by ring, R_succ]; right; simpa [bp] using h
  | succ k ih =>
    intro r x y v h
    rw [show k + 1 + 1 + r = (k + 1 + r) + 1 by ring, R_succ]
    left
    exact R_symm _ _ _ _ (ih r (x + y) x v (by simpa [bp] using h))

theorem bp_succ (k : ℕ) : ∀ x y, bp (k + 1) x y =
    (fib (k + 2) * x + fib (k + 1) * y, fib (k + 1) * x + fib k * y) := by
  induction k with
  | zero => intro x y; simp [bp]
  | succ k ih =>
    intro x y
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl]
    simp only [bp] at ih ⊢
    rw [ih]
    simp only [Prod.mk.injEq]
    have e1 : fib (k + 1 + 2) = fib (k + 1) + fib (k + 2) := fib_add_two
    have e2 : fib (k + 2) = fib k + fib (k + 1) := fib_add_two
    have e3 : fib (k + 1 + 1) = fib (k + 2) := rfl
    simp only [e1, e3, e2]
    constructor <;> ring

theorem Phi_bp (k : ℕ) : ∀ m x y, Phi (k + m) x y = Phi m (bp k x y).1 (bp k x y).2 := by
  induction k with
  | zero => intro m x y; simp [bp]
  | succ k ih =>
    intro m x y
    rw [show k + 1 + m = (k + m) + 1 by ring, Phi_succ]
    simp only [bp]
    exact ih m (x + y) x

/-- diff after k B-steps is at least fib (k+1). -/
theorem bp_diff (k x y : ℕ) (hy : 1 ≤ y) (hxy : y < x) :
    (bp k x y).2 + fib (k + 1) ≤ (bp k x y).1 := by
  rcases k with _ | k
  · simp [bp]; omega
  · rw [bp_succ]
    simp only
    have h1 : fib (k + 2) = fib k + fib (k + 1) := fib_add_two
    rw [show k + 1 + 1 = k + 2 by ring, h1]
    have a1 : fib k * (y + 1) ≤ fib k * x := Nat.mul_le_mul_left _ hxy
    have a2 : fib (k + 1) * 1 ≤ fib (k + 1) * y := Nat.mul_le_mul_left _ hy
    nlinarith

theorem bp_le (k : ℕ) : ∀ x y, y ≤ x → (bp k x y).2 ≤ (bp k x y).1 := by
  induction k with
  | zero => intro x y h; simpa [bp] using h
  | succ k ih => intro x y h; simp only [bp]; exact ih _ _ (by omega)

theorem fib_mul_ge (a b : ℕ) : fib (a + b) ≤ fib (a + 1) * fib (b + 1) := by
  rcases b with _ | b
  · simp [fib_le_fib_succ]
  · have := fib_add a b
    rw [show a + (b + 1) = a + b + 1 by ring, this]
    have h1 : fib a ≤ fib (a + 1) := fib_le_fib_succ
    rw [show b + 1 + 1 = b + 2 by ring, fib_add_two]
    have : fib a * fib b ≤ fib (a + 1) * fib b := Nat.mul_le_mul_right _ h1
    nlinarith

/-- second largest bound. -/
theorem second (j x y v : ℕ) (hy : 1 ≤ y) (hxy : y < x) (h : R (j + 1) x y v) :
    v = Phi (j + 1) x y ∨ v + fib j ≤ Phi (j + 1) x y := by
  rcases peel _ _ _ _ h with e | ⟨k, r, hk, hr⟩
  · left; exact e
  · right
    have hle := bp_le k x y hxy.le
    have hd := bp_diff k x y hy hxy
    set X := (bp k x y).1
    set Y := (bp k x y).2
    have hb := R_bound r _ _ _ (by omega) hr
    have hP : Phi (j + 1) x y = Phi (r + 1) X Y := by
      rw [← hk, show k + 1 + r = k + (r + 1) by ring, Phi_bp]
    rw [hP]
    have hm := fib_mul_ge k r
    have : fib (k + 1) * fib (r + 1) ≤ (X - Y) * fib (r + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold Phi at hb ⊢
    rw [show r + 1 + 2 = r + 3 by ring, show r + 1 + 1 = r + 2 by ring, fib_add_two (n := r + 1)]
    rw [show r + 1 + 1 = r + 2 by ring] at *
    have ej : j = k + r := by omega
    subst ej
    have e2 : (X - Y) * fib (r + 1) + Y * fib (r + 1) = X * fib (r + 1) := by
      rw [← add_mul]; congr 1; omega
    nlinarith


theorem fN (N k m : ℕ) (h : m = N + k + 1) :
    fib m = fib k * fib N + fib (k + 1) * fib (N + 1) := by
  subst h; rw [show N + k + 1 = k + N + 1 by ring]; exact fib_add k N

theorem fibs (N : ℕ) :
    fib (N + 2) = 1 * fib N + 1 * fib (N + 1) ∧
    fib (N + 3) = 1 * fib N + 2 * fib (N + 1) ∧
    fib (N + 4) = 2 * fib N + 3 * fib (N + 1) ∧
    fib (N + 5) = 3 * fib N + 5 * fib (N + 1) ∧
    fib (N + 6) = 5 * fib N + 8 * fib (N + 1) ∧
    fib (N + 7) = 8 * fib N + 13 * fib (N + 1) ∧
    fib (N + 8) = 13 * fib N + 21 * fib (N + 1) ∧
    fib (N + 9) = 21 * fib N + 34 * fib (N + 1) ∧
    fib (N + 10) = 34 * fib N + 55 * fib (N + 1) ∧
    fib (N + 11) = 55 * fib N + 89 * fib (N + 1) ∧
    fib (N + 12) = 89 * fib N + 144 * fib (N + 1) ∧
    fib (N + 13) = 144 * fib N + 233 * fib (N + 1) ∧
    fib (N + 14) = 233 * fib N + 377 * fib (N + 1) ∧
    fib (N + 15) = 377 * fib N + 610 * fib (N + 1) ∧
    fib (N + 16) = 610 * fib N + 987 * fib (N + 1) ∧
    fib (N + 17) = 987 * fib N + 1597 * fib (N + 1) ∧
    fib (N + 18) = 1597 * fib N + 2584 * fib (N + 1) ∧
    fib (N + 19) = 2584 * fib N + 4181 * fib (N + 1) ∧
    fib (N + 20) = 4181 * fib N + 6765 * fib (N + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fN N 1 _ rfl
  · exact fN N 2 _ rfl
  · exact fN N 3 _ rfl
  · exact fN N 4 _ rfl
  · exact fN N 5 _ rfl
  · exact fN N 6 _ rfl
  · exact fN N 7 _ rfl
  · exact fN N 8 _ rfl
  · exact fN N 9 _ rfl
  · exact fN N 10 _ rfl
  · exact fN N 11 _ rfl
  · exact fN N 12 _ rfl
  · exact fN N 13 _ rfl
  · exact fN N 14 _ rfl
  · exact fN N 15 _ rfl
  · exact fN N 16 _ rfl
  · exact fN N 17 _ rfl
  · exact fN N 18 _ rfl
  · exact fN N 19 _ rfl

theorem fr (n a b c : ℕ) (ha : a = n) (hb : b = n + 1) (hc : c = n + 2) :
    fib c = fib a + fib b := by
  subst ha hb hc; exact fib_add_two

theorem c9 (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≠ 2) (h4 : p ≠ 4) (h6 : p ≠ 6) :
    21 * fib (p + 1) ≤ 34 * fib p := by
  have key : ∀ i, 21 * fib (i + 9) ≤ 34 * fib (i + 8) ∧ 21 * fib (i + 10) ≤ 34 * fib (i + 9) := by
    intro i
    induction i with
    | zero => norm_num [fib_add_two]
    | succ i ih =>
      refine ⟨by simpa [show i + 1 + 9 = i + 10 by ring, show i + 1 + 8 = i + 9 by ring] using ih.2, ?_⟩
      have e1 := fr (i + 9) (i + 9) (i + 10) (i + 1 + 10) rfl rfl (by ring)
      have e2 := fr (i + 8) (i + 8) (i + 9) (i + 1 + 9) rfl rfl (by ring)
      have := ih.1
      have := ih.2
      omega
  rcases (by omega : p = 1 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ 8 ≤ p) with rfl | rfl | rfl | rfl | hp
  · norm_num [fib_add_two]
  · norm_num [fib_add_two]
  · norm_num [fib_add_two]
  · norm_num [fib_add_two]
  · obtain ⟨i, rfl⟩ : ∃ i, p = i + 8 := ⟨p - 8, by omega⟩
    exact (key i).1

theorem c8 (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≠ 2) (h4 : p ≠ 4) (h6 : p ≠ 6) :
    ∀ q, 21 * fib (p + q) ≤ fib p * fib (q + 8) ∧ 21 * fib (p + q + 1) ≤ fib p * fib (q + 9) := by
  intro q
  induction q with
  | zero =>
    refine ⟨by norm_num [fib_add_two]; omega, ?_⟩
    have := c9 p h1 h2 h4 h6
    norm_num [fib_add_two] at this ⊢
    omega
  | succ q ih =>
    refine ⟨by simpa [show p + (q + 1) = p + q + 1 by ring, show q + 1 + 8 = q + 9 by ring] using ih.2, ?_⟩
    have e1 := fr (p + q) (p + q) (p + q + 1) (p + (q + 1) + 1) rfl rfl (by ring)
    have e2 := fr (q + 8) (q + 8) (q + 9) (q + 1 + 9) rfl rfl (by ring)
    rw [e1, e2]
    have := ih.1
    have := ih.2
    nlinarith

theorem cost (p q : ℕ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hp2 : p ≠ 2) (hp4 : p ≠ 4) (hp6 : p ≠ 6)
    (hq2 : q ≠ 2) (hq4 : q ≠ 4) (hq6 : q ≠ 6) : 21 * fib (p + q - 8) ≤ fib p * fib q := by
  by_cases hq : 8 ≤ q
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 8 := ⟨q - 8, by omega⟩
    rw [show p + (q' + 8) - 8 = p + q' by omega]
    exact (c8 p hp1 hp2 hp4 hp6 q').1
  by_cases hp : 8 ≤ p
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 8 := ⟨p - 8, by omega⟩
    rw [show p' + 8 + q - 8 = q + p' by omega, Nat.mul_comm (fib (p' + 8)) (fib q)]
    exact (c8 q hq1 hq2 hq4 hq6 p').1
  interval_cases p <;> interval_cases q <;> simp_all [fib_add_two]

theorem bp21 (k : ℕ) : bp k 2 1 = (fib (k + 3), fib (k + 2)) := by
  rcases k with _ | k
  · rfl
  · rw [bp_succ]
    have e1 := fr (k + 2) (k + 2) (k + 3) (k + 1 + 3) rfl rfl (by ring)
    have e2 := fr (k + 1) (k + 1) (k + 2) (k + 3) rfl rfl (by ring)
    have e3 := fr k k (k + 1) (k + 2) rfl rfl (by ring)
    simp only [Prod.mk.injEq, show k + 1 + 2 = k + 3 by ring]
    constructor <;> omega

def v1 (N : ℕ) : ℕ := fib (N + 18)
def v2 (N : ℕ) : ℕ := Phi (N + 12) 5 2
def v3 (N : ℕ) : ℕ := Phi (N + 10) 13 5
def v4 (N : ℕ) : ℕ := Phi (N + 8) 34 13
def v5 (N : ℕ) : ℕ := Phi (N + 6) 89 34

set_option maxHeartbeats 4000000 in
theorem classify (N v : ℕ) (h : R (N + 15) 1 1 v) :
    v = v1 N ∨ v = v2 N ∨ v = v3 N ∨ v = v4 N ∨ v ≤ v5 N := by
  obtain ⟨f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20⟩ := fibs N
  have hv1 : v1 N = 1597 * fib N + 2584 * fib (N + 1) := by
    have h' : v1 N = fib (N + 18) := rfl
    linarith
  have hv2 : v2 N = 1453 * fib N + 2351 * fib (N + 1) := by
    have h := Phi_def (N + 12) 5 2
    simp only [add_assoc, Nat.reduceAdd] at h
    have h' : v2 N = Phi (N + 12) 5 2 := rfl
    linarith
  have hv3 : v3 N = 1432 * fib N + 2317 * fib (N + 1) := by
    have h := Phi_def (N + 10) 13 5
    simp only [add_assoc, Nat.reduceAdd] at h
    have h' : v3 N = Phi (N + 10) 13 5 := rfl
    linarith
  have hv4 : v4 N = 1429 * fib N + 2312 * fib (N + 1) := by
    have h := Phi_def (N + 8) 34 13
    simp only [add_assoc, Nat.reduceAdd] at h
    have h' : v4 N = Phi (N + 8) 34 13 := rfl
    linarith
  have hv5 : v5 N = 1429 * fib N + 2311 * fib (N + 1) := by
    have h := Phi_def (N + 6) 89 34
    simp only [add_assoc, Nat.reduceAdd] at h
    have h' : v5 N = Phi (N + 6) 89 34 := rfl
    linarith
  rw [R_succ] at h
  have h' : R (N + 14) 2 1 v := by
    rcases h with h | h
    · exact R_symm _ _ _ _ h
    · exact h
  clear h
  rcases peel _ _ _ _ h' with e | ⟨k, r, hk, hr⟩
  · left
    clear h'
    have h := Phi_def (N + 14) 2 1
    simp only [add_assoc, Nat.reduceAdd] at h
    linarith
  clear h'
  rw [bp21] at hr
  simp only at hr
  have e4 := fr (k + 2) (k + 2) (k + 3) (k + 4) rfl rfl (by ring)
  rw [show fib (k + 3) + fib (k + 2) = fib (k + 4) by omega] at hr
  clear e4
  by_cases hk1 : k = 1
  · subst hk1
    have hr' : R (N + 11 + 1) 5 2 v := by
      rw [show N + 11 + 1 = r by omega]; simpa [fib_add_two] using hr
    clear hr
    rcases second (N + 11) 5 2 v (by norm_num) (by norm_num) hr' with e | e <;> clear hr'
    · right; left; subst e; rfl
    · right; right; right; right
      rw [show N + 11 + 1 = N + 12 by ring, show Phi (N + 12) 5 2 = v2 N from rfl, hv2] at e
      linarith
  by_cases hk3 : k = 3
  · subst hk3
    have hr' : R (N + 9 + 1) 13 5 v := by
      rw [show N + 9 + 1 = r by omega]; simpa [fib_add_two] using hr
    clear hr
    rcases second (N + 9) 13 5 v (by norm_num) (by norm_num) hr' with e | e <;> clear hr'
    · right; right; left; subst e; rfl
    · right; right; right; right
      rw [show N + 9 + 1 = N + 10 by ring, show Phi (N + 10) 13 5 = v3 N from rfl, hv3] at e
      linarith
  by_cases hk5 : k = 5
  · subst hk5
    have hr' : R (N + 7 + 1) 34 13 v := by
      rw [show N + 7 + 1 = r by omega]; simpa [fib_add_two] using hr
    clear hr
    rcases second (N + 7) 34 13 v (by norm_num) (by norm_num) hr' with e | e <;> clear hr'
    · right; right; right; left; subst e; rfl
    · right; right; right; right
      rw [show N + 7 + 1 = N + 8 by ring, show Phi (N + 8) 34 13 = v4 N from rfl, hv4] at e
      linarith
  by_cases hr1 : r = 1
  · subst hr1
    have hk' : k = N + 12 := by omega
    subst hk'
    simp only [R_succ, R_zero] at hr
    rw [show N + 12 + 4 = N + 16 by ring, show N + 12 + 2 = N + 14 by ring] at hr
    rcases hr with e | e
    · right; left; linarith
    · right; right; right; right; linarith
  by_cases hr3 : r = 3
  · subst hr3
    have hk' : k = N + 10 := by omega
    subst hk'
    simp only [R_succ, R_zero] at hr
    rw [show N + 10 + 4 = N + 14 by ring, show N + 10 + 2 = N + 12 by ring] at hr
    rcases hr with ((e | e) | (e | e)) | ((e | e) | (e | e))
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; left; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
  by_cases hr5 : r = 5
  · subst hr5
    have hk' : k = N + 8 := by omega
    subst hk'
    simp only [R_succ, R_zero] at hr
    rw [show N + 8 + 4 = N + 12 by ring, show N + 8 + 2 = N + 10 by ring] at hr
    rcases hr with ((((e | e) | (e | e)) | ((e | e) | (e | e))) | (((e | e) | (e | e)) | ((e | e) | (e | e)))) | ((((e | e) | (e | e)) | ((e | e) | (e | e))) | (((e | e) | (e | e)) | ((e | e) | (e | e))))
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; left; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
    · right; right; right; right; linarith
  · right; right; right; right
    have hb := R_bound r _ _ _ (fib_mono (by omega)) hr
    clear hr
    have hc := cost (k + 1) (r + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hid := fib_add (r + 1) (k + 3)
    rw [show k + 1 + (r + 1) - 8 = N + 7 by omega] at hc
    rw [show r + 1 + (k + 3) + 1 = N + 18 by omega, show r + 1 + 1 = r + 2 by ring,
      show k + 3 + 1 = k + 4 by ring] at hid
    have e2 := fr (k + 1) (k + 1) (k + 2) (k + 3) rfl rfl (by ring)
    unfold Phi at hb
    rw [e2, mul_add] at hid
    linarith

theorem pres (N k r x y : ℕ) (hkr : k + 1 + r = N + 14) (hb : bp k 2 1 = (x, y)) :
    R (N + 15) 1 1 (Phi r (x + y) y) := by
  rw [R_succ]; right
  show R (N + 14) 2 1 _
  rw [← hkr]
  apply sPath
  rw [hb]
  exact R_allB _ _ _

theorem row_bound (n : ℕ) : ∀ v ∈ rowValues n, v ≤ fib (n + 2) := by
  induction n with
  | zero => intro v hv; rw [mem_row_zero] at hv; subst hv; decide
  | succ n ih =>
    intro v hv
    rw [mem_row_succ] at hv
    have e := fr (n + 1) (n + 1) (n + 2) (n + 1 + 2) rfl rfl (by ring)
    have e2 := fr n n (n + 1) (n + 2) rfl rfl (by ring)
    rcases hv with hv | hv
    · have := R_bound n 1 1 v le_rfl hv
      unfold Phi at this
      omega
    · have := ih v hv
      omega

theorem getD4 (S : Finset ℕ) (a b c d e : ℕ) (hab : b < a) (hbc : c < b) (hcd : d < c)
    (hde : e < d)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (h : ∀ x ∈ S, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x ≤ e) :
    ((S.sort (· ≤ ·)).reverse.getD 4 0) = e := by
  have key : (S.sort (· ≤ ·)).reverse =
      [a, b, c, d, e] ++ ((S.filter (· < e)).sort (· ≤ ·)).reverse := by
    have p1 : List.Pairwise (fun x y => y < x) (S.sort (· ≤ ·)).reverse := by
      rw [List.pairwise_reverse]
      exact (Finset.sortedLT_sort S).pairwise
    have p2 : List.Pairwise (fun x y => y < x)
        ([a, b, c, d, e] ++ ((S.filter (· < e)).sort (· ≤ ·)).reverse) := by
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · simp
        omega
      · rw [List.pairwise_reverse]
        exact (Finset.sortedLT_sort _).pairwise
      · intro x hx y hy
        rw [List.mem_reverse, Finset.mem_sort, Finset.mem_filter] at hy
        simp at hx
        omega
    apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (p1.imp le_of_lt) (p2.imp le_of_lt)
    apply (List.perm_ext_iff_of_nodup (p1.imp ne_of_gt) (p2.imp ne_of_gt)).2
    intro x
    simp only [List.mem_reverse, Finset.mem_sort, List.mem_append, List.mem_cons,
      List.not_mem_nil, Finset.mem_filter, or_false]
    constructor
    · intro hx
      rcases h x hx with h1 | h1 | h1 | h1 | h1
      · left; left; exact h1
      · left; right; left; exact h1
      · left; right; right; left; exact h1
      · left; right; right; right; left; exact h1
      · rcases Nat.lt_or_eq_of_le h1 with h1 | h1
        · right; exact ⟨hx, h1⟩
        · left; right; right; right; right; exact h1
    · rintro ((rfl | rfl | rfl | rfl | rfl) | ⟨hx, _⟩)
      · exact ha
      · exact hb
      · exact hc
      · exact hd
      · exact he
      · exact hx
  rw [key]
  rfl

theorem s_pow2 (n : ℕ) : stern (2 ^ n) = 1 := by
  induction n with
  | zero => exact s_one
  | succ n ih => rw [pow_succ, mul_comm, s_even, ih]

theorem s_pow2_sub (n : ℕ) : stern (2 ^ n - 1) = n := by
  induction n with
  | zero => exact s_zero
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 by rw [pow_succ]; omega, s_odd,
      show 2 ^ n - 1 + 1 = 2 ^ n by omega, ih, s_pow2]

theorem T_eq (n : ℕ) : ∀ k, k < 2 ^ n → OMA.S_oeis_a244475.T n k = stern (2 ^ n + k) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    simp [OMA.S_oeis_a244475.T, s_one]
  | succ n ih =>
    intro k hk
    rw [OMA.S_oeis_a244475.T]
    by_cases h0 : k = 0
    · subst h0; simp [s_pow2]
    rw [if_neg h0]
    by_cases hl : k = 2 ^ (n + 1) - 1
    · rw [if_pos hl, hl, show 2 ^ (n + 1) + (2 ^ (n + 1) - 1) = 2 ^ (n + 2) - 1 by
        rw [pow_succ 2 (n + 1)]; omega, s_pow2_sub]
    rw [if_neg hl]
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    by_cases he : k % 2 = 0
    · rw [if_pos he, ih (k / 2) (by omega)]
      rw [show 2 ^ (n + 1) + k = 2 * (2 ^ n + k / 2) by omega, s_even]
    · rw [if_neg he, ih (k / 2) (by omega), ih (k / 2 + 1) (by omega)]
      rw [show 2 ^ (n + 1) + k = 2 * (2 ^ n + k / 2) + 1 by omega, s_odd]
      rfl

theorem image_T (n : ℕ) :
    (Finset.range (2 ^ n)).image (OMA.S_oeis_a244475.T n) = rowValues n := by
  ext v
  simp only [Finset.mem_image, Finset.mem_range, rowValues, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨2 ^ n + k, ⟨by omega, by rw [pow_succ]; omega⟩, (T_eq n k hk).symm⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    by_cases hu : u = 2 ^ (n + 1)
    · refine ⟨0, Nat.pos_of_ne_zero (by positivity), ?_⟩
      rw [T_eq n 0 (by positivity), hu, add_zero, s_pow2, s_pow2]
    · refine ⟨u - 2 ^ n, by rw [pow_succ] at h2; omega, ?_⟩
      rw [T_eq n _ (by rw [pow_succ] at h2; omega)]
      congr 1; omega

theorem a_eq (n : ℕ) : OMA.S_oeis_a244475.a n = ((rowValues n).sort (· ≤ ·)).reverse.getD 4 0 := by
  unfold OMA.S_oeis_a244475.a
  rw [image_T]

set_option maxHeartbeats 4000000 in
theorem a_big (N : ℕ) : OMA.S_oeis_a244475.a (N + 16) = v5 N := by
  obtain ⟨f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20⟩ := fibs N
  have hv1 : v1 N = 1597 * fib N + 2584 * fib (N + 1) := by
    have h' : v1 N = fib (N + 18) := rfl
    linarith
  have hv2 : v2 N = 1453 * fib N + 2351 * fib (N + 1) := by
    have h := Phi_def (N + 12) 5 2
    simp only [add_assoc, Nat.reduceAdd] at h
    have h' : v2 N = Phi (N + 12) 5 2 := rfl
    linarith
  have hv3 : v3 N = 1432 * fib N + 2317 * fib (N + 1) := by
    have h := Phi_def (N + 10) 13 5
    simp only [add_assoc, Nat.reduceAdd] at h
    have h' : v3 N = Phi (N + 10) 13 5 := rfl
    linarith
  have hv4 : v4 N = 1429 * fib N + 2312 * fib (N + 1) := by
    have h := Phi_def (N + 8) 34 13
    simp only [add_assoc, Nat.reduceAdd] at h
    have h' : v4 N = Phi (N + 8) 34 13 := rfl
    linarith
  have hv5 : v5 N = 1429 * fib N + 2311 * fib (N + 1) := by
    have h := Phi_def (N + 6) 89 34
    simp only [add_assoc, Nat.reduceAdd] at h
    have h' : v5 N = Phi (N + 6) 89 34 := rfl
    linarith
  have hpos : 0 < fib (N + 1) := fib_pos.2 (by omega)
  rw [a_eq]
  refine getD4 _ (v1 N) (v2 N) (v3 N) (v4 N) (v5 N) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [mem_row_succ]; left
    have := R_allB (N + 15) 1 1
    have e : Phi (N + 15) 1 1 = v1 N := by
      have h := Phi_def (N + 15) 1 1
      simp only [add_assoc, Nat.reduceAdd] at h
      have h' : v1 N = fib (N + 18) := rfl
      linarith
    rw [e] at this; exact this
  · rw [mem_row_succ]; left
    exact pres N 1 (N + 12) 3 2 (by omega) rfl
  · rw [mem_row_succ]; left
    exact pres N 3 (N + 10) 8 5 (by omega) rfl
  · rw [mem_row_succ]; left
    exact pres N 5 (N + 8) 21 13 (by omega) rfl
  · rw [mem_row_succ]; left
    exact pres N 7 (N + 6) 55 34 (by omega) rfl
  · intro x hx
    rw [mem_row_succ] at hx
    rcases hx with hx | hx
    · exact classify N x hx
    · right; right; right; right
      have := row_bound _ x hx
      rw [show N + 15 + 2 = N + 17 by ring] at this
      linarith

def allR : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, a, b, P => P (a + b)
  | j + 1, a, b, P => allR j a (a + b) P && allR j (a + b) b P

def exR : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, v => a + b == v
  | j + 1, a, b, v => exR j a (a + b) v || exR j (a + b) b v

theorem allR_sound (j : ℕ) : ∀ a b P v, allR j a b P = true → R j a b v → P v = true := by
  induction j with
  | zero => intro a b P v h hv; rw [R_zero] at hv; subst hv; simpa [allR] using h
  | succ j ih =>
    intro a b P v h hv
    simp only [allR, Bool.and_eq_true] at h
    rw [R_succ] at hv
    rcases hv with hv | hv
    · exact ih _ _ _ _ h.1 hv
    · exact ih _ _ _ _ h.2 hv

theorem exR_sound (j : ℕ) : ∀ a b v, exR j a b v = true → R j a b v := by
  induction j with
  | zero => intro a b v h; rw [R_zero]; simp [exR] at h; omega
  | succ j ih =>
    intro a b v h
    simp only [exR, Bool.or_eq_true] at h
    rw [R_succ]
    rcases h with h | h
    · left; exact ih _ _ _ h
    · right; exact ih _ _ _ h

theorem row_all (P : ℕ → Bool) (h1 : P 1 = true) (n : ℕ) :
    (∀ d < n, allR d 1 1 P = true) → ∀ v ∈ rowValues n, P v = true := by
  induction n with
  | zero => intro _ v hv; rw [mem_row_zero] at hv; subst hv; exact h1
  | succ n ih =>
    intro h v hv
    rw [mem_row_succ] at hv
    rcases hv with hv | hv
    · exact allR_sound n 1 1 P v (h n (by omega)) hv
    · exact ih (fun d hd => h d (by omega)) v hv

theorem row_ex (v : ℕ) (n : ℕ) : (∃ d < n, exR d 1 1 v = true) → v ∈ rowValues n := by
  induction n with
  | zero => rintro ⟨d, hd, _⟩; omega
  | succ n ih =>
    rintro ⟨d, hd, h⟩
    rw [mem_row_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
    · right; exact ih ⟨d, hd, h⟩
    · left; exact exR_sound _ _ _ _ h

theorem one_mem (n : ℕ) : 1 ∈ rowValues n := by
  induction n with
  | zero => exact (mem_row_zero 1).2 rfl
  | succ n ih => exact (mem_row_succ n 1).2 (Or.inr ih)

theorem a_of (n a1 a2 a3 a4 a5 : ℕ) (h12 : a2 < a1) (h23 : a3 < a2) (h34 : a4 < a3) (h45 : a5 < a4)
    (hall : ∀ d < n, allR d 1 1
      (fun x => x == a1 || x == a2 || x == a3 || x == a4 || decide (x ≤ a5)) = true)
    (h1 : 1 ≤ a5)
    (e1 : a1 ∈ rowValues n) (e2 : a2 ∈ rowValues n)
    (e3 : a3 ∈ rowValues n) (e4 : a4 ∈ rowValues n)
    (e5 : a5 ∈ rowValues n) : OMA.S_oeis_a244475.a n = a5 := by
  rw [a_eq]
  refine getD4 _ a1 a2 a3 a4 a5 h12 h23 h34 h45 e1 e2 e3 e4 e5 ?_
  intro x hx
  have := row_all _ (by simp [h1]) n hall x hx
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  omega

theorem a3 : OMA.S_oeis_a244475.a 3 = 1 := a_of 3 5 4 3 2 1 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (one_mem 3)
theorem a4 : OMA.S_oeis_a244475.a 4 = 3 := a_of 4 8 7 5 4 3 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a5 : OMA.S_oeis_a244475.a 5 = 9 := a_of 5 13 12 11 10 9 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a6 : OMA.S_oeis_a244475.a 6 = 16 := a_of 6 21 19 18 17 16 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a7 : OMA.S_oeis_a244475.a 7 = 27 := a_of 7 34 31 30 29 27 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a8 : OMA.S_oeis_a244475.a 8 = 46 := a_of 8 55 50 49 47 46 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a9 : OMA.S_oeis_a244475.a 9 = 76 := a_of 9 89 81 80 79 76 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a10 : OMA.S_oeis_a244475.a 10 = 123 := a_of 10 144 131 129 128 123 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a11 : OMA.S_oeis_a244475.a 11 = 207 := a_of 11 233 212 209 208 207 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a12 : OMA.S_oeis_a244475.a 12 = 335 := a_of 12 377 343 338 337 335 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a13 : OMA.S_oeis_a244475.a 13 = 545 := a_of 13 610 555 547 546 545 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a14 : OMA.S_oeis_a244475.a 14 = 882 := a_of 14 987 898 885 883 882 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a15 : OMA.S_oeis_a244475.a 15 = 1428 := a_of 15 1597 1453 1432 1429 1428 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
  (row_ex _ _ (by decide +kernel)) (row_ex _ _ (by decide +kernel))
theorem a16 : OMA.S_oeis_a244475.a 16 = 2311 := by rw [a_big 0]; rfl
theorem a17 : OMA.S_oeis_a244475.a 17 = 3740 := by rw [a_big 1]; rfl

theorem a_rec (m : ℕ) : OMA.S_oeis_a244475.a (m + 18) =
    OMA.S_oeis_a244475.a (m + 17) + OMA.S_oeis_a244475.a (m + 16) := by
  rw [show m + 18 = (m + 2) + 16 by ring, show m + 17 = (m + 1) + 16 by ring, a_big, a_big, a_big]
  unfold v5 Phi
  simp only [show m + 2 + 6 + 2 = m + 10 by ring, show m + 2 + 6 + 1 = m + 9 by ring,
    show m + 1 + 6 + 2 = m + 9 by ring, show m + 1 + 6 + 1 = m + 8 by ring,
    show m + 6 + 2 = m + 8 by ring, show m + 6 + 1 = m + 7 by ring]
  have e1 := fr (m + 8) (m + 8) (m + 9) (m + 10) rfl rfl rfl
  have e2 := fr (m + 7) (m + 7) (m + 8) (m + 9) rfl rfl rfl
  rw [e1, e2]
  ring

end A244475W

open PowerSeries A244475W in
theorem OMA.solution : type_of% @OMA.S_oeis_a244475.main := by
  have hR : (X : PowerSeries ℚ) ^ 3 * (X ^ 14 + X ^ 13 + X ^ 12 + 2 * X ^ 11 + 3 * X ^ 10 + 5 * X ^ 9 +
      8 * X ^ 8 + X ^ 7 + 3 * X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1) =
      X ^ 17 + X ^ 16 + X ^ 15 + 2 * X ^ 14 + 3 * X ^ 13 + 5 * X ^ 12 + 8 * X ^ 11 + X ^ 10 +
      3 * X ^ 9 + 3 * X ^ 8 + 2 * X ^ 7 + 4 * X ^ 6 + 5 * X ^ 5 + 2 * X ^ 4 + X ^ 3 := by ring
  rw [hR]
  ext k
  rcases lt_or_ge k 18 with g | g
  · interval_cases k <;>
      simp [mul_sub, coeff_mul_X_pow', coeff_X_pow, ← map_ofNat C, coeff_C_mul_X_pow,
        coeff_succ_mul_X, coeff_zero_mul_X, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
        a15, a16, a17] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 18 := ⟨k - 18, by omega⟩
    have h := a_rec m
    simp [mul_sub, coeff_mul_X_pow', coeff_X_pow, ← map_ofNat C, coeff_C_mul_X_pow,
      coeff_succ_mul_X]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), h]
    push_cast
    ring
