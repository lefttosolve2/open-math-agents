import OMAStatements.S_oeis_a395348
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Proof of OEIS A395348 conjecture

We construct explicit closed-form sequences `B` (Black, A395348) and `R` (Red, A395349) for the
alternating queen placement game on the counterclockwise square spiral:
- Every Black queen lies on rows `y ∈ {0, 1}` with `x ∉ {-1, 2}` and `x + y` even.
- Every Red queen lies on columns `x ∈ {-1, 2}` with `y ∉ {0, 1}` and `x + y` odd.

Consequently:
1. No Black queen and Red queen ever share a row, column, diagonal, or antidiagonal.
2. For each turn `n`, every earlier cell `k < B n` (resp. `k < R n`) is either already occupied
   or attacked by an existing opposing queen, via explicit linear witness indices.
3. Thus `(B, R)` is the unique solution to `IsA395348Game`, establishing both existence and the
   conjectured recurrence `B (n + 4) = B n + 8 * n + 34` for all `n ≥ 2`.
-/

namespace A395348Proof

open OMA.S_oeis_a395348

/-! ### 1. Exact properties of `spiral` -/

lemma ring_sq_diff {r : ℕ} (hr : 1 ≤ r) : (2 * r + 1) ^ 2 = (2 * r - 1) ^ 2 + 8 * r := by
  have h2 : 1 ≤ 2 * r := by omega
  zify [h2]
  ring

lemma ring_sq_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ (2 * r - 1) ^ 2 := by
  have : 1 ≤ 2 * r - 1 := by omega
  nlinarith

lemma ring_of_bounds {k r : ℕ} (hr : 1 ≤ r) (h1 : (2 * r - 1) ^ 2 ≤ k)
    (h2 : k < (2 * r + 1) ^ 2) : (Nat.sqrt k + 1) / 2 = r := by
  have hs1 : 2 * r - 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by simpa [sq] using h1)
  have hs2 : Nat.sqrt k < 2 * r + 1 := Nat.sqrt_lt'.mpr (by simpa [sq] using h2)
  omega

lemma spiral_pos_bounds {k : ℕ} (hk : 0 < k) :
    let r := (Nat.sqrt k + 1) / 2
    1 ≤ r ∧ (2 * r - 1) ^ 2 ≤ k ∧ k < (2 * r + 1) ^ 2 ∧ k - (2 * r - 1) ^ 2 < 8 * r := by
  have hs1 : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
  have hlo : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have hhi : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  set s := Nat.sqrt k
  set r := (s + 1) / 2
  have hr1 : 1 ≤ r := by omega
  have hsr1 : 2 * r - 1 ≤ s := by omega
  have hsr2 : s + 1 ≤ 2 * r + 1 := by omega
  have h1 : (2 * r - 1) ^ 2 ≤ k := by
    have : (2 * r - 1) * (2 * r - 1) ≤ s * s := Nat.mul_le_mul hsr1 hsr1
    nlinarith
  have h2 : k < (2 * r + 1) ^ 2 := by
    have : (s + 1) * (s + 1) ≤ (2 * r + 1) * (2 * r + 1) := Nat.mul_le_mul hsr2 hsr2
    nlinarith
  have hdiff := ring_sq_diff hr1
  refine ⟨hr1, h1, h2, by omega⟩

lemma spiral_right {r t : ℕ} (hr : 1 ≤ r) (ht : t < 2 * r) :
    spiral ((2 * r - 1) ^ 2 + t) = ((r : ℤ), -(r : ℤ) + 1 + (t : ℤ)) := by
  have hk_pos : (2 * r - 1) ^ 2 + t ≠ 0 := by have := ring_sq_pos hr; omega
  have hlt : (2 * r - 1) ^ 2 + t < (2 * r + 1) ^ 2 := by have := ring_sq_diff hr; omega
  have hring : (Nat.sqrt ((2 * r - 1) ^ 2 + t) + 1) / 2 = r :=
    ring_of_bounds hr (Nat.le_add_right _ _) hlt
  unfold spiral
  rw [if_neg hk_pos]
  dsimp only
  rw [hring, Nat.add_sub_cancel_left, if_pos ht]

lemma spiral_top {r t : ℕ} (hr : 1 ≤ r) (ht1 : 2 * r ≤ t) (ht2 : t < 4 * r) :
    spiral ((2 * r - 1) ^ 2 + t) = (3 * (r : ℤ) - 1 - (t : ℤ), (r : ℤ)) := by
  have hk_pos : (2 * r - 1) ^ 2 + t ≠ 0 := by have := ring_sq_pos hr; omega
  have hlt : (2 * r - 1) ^ 2 + t < (2 * r + 1) ^ 2 := by have := ring_sq_diff hr; omega
  have hring : (Nat.sqrt ((2 * r - 1) ^ 2 + t) + 1) / 2 = r :=
    ring_of_bounds hr (Nat.le_add_right _ _) hlt
  unfold spiral
  rw [if_neg hk_pos]
  dsimp only
  rw [hring, Nat.add_sub_cancel_left, if_neg (by omega), if_pos ht2]

lemma spiral_left {r t : ℕ} (hr : 1 ≤ r) (ht1 : 4 * r ≤ t) (ht2 : t < 6 * r) :
    spiral ((2 * r - 1) ^ 2 + t) = (-(r : ℤ), 5 * (r : ℤ) - 1 - (t : ℤ)) := by
  have hk_pos : (2 * r - 1) ^ 2 + t ≠ 0 := by have := ring_sq_pos hr; omega
  have hlt : (2 * r - 1) ^ 2 + t < (2 * r + 1) ^ 2 := by have := ring_sq_diff hr; omega
  have hring : (Nat.sqrt ((2 * r - 1) ^ 2 + t) + 1) / 2 = r :=
    ring_of_bounds hr (Nat.le_add_right _ _) hlt
  unfold spiral
  rw [if_neg hk_pos]
  dsimp only
  rw [hring, Nat.add_sub_cancel_left, if_neg (by omega), if_neg (by omega), if_pos ht2]

lemma spiral_bot {r t : ℕ} (hr : 1 ≤ r) (ht1 : 6 * r ≤ t) (ht2 : t < 8 * r) :
    spiral ((2 * r - 1) ^ 2 + t) = (-7 * (r : ℤ) + 1 + (t : ℤ), -(r : ℤ)) := by
  have hk_pos : (2 * r - 1) ^ 2 + t ≠ 0 := by have := ring_sq_pos hr; omega
  have hlt : (2 * r - 1) ^ 2 + t < (2 * r + 1) ^ 2 := by have := ring_sq_diff hr; omega
  have hring : (Nat.sqrt ((2 * r - 1) ^ 2 + t) + 1) / 2 = r :=
    ring_of_bounds hr (Nat.le_add_right _ _) hlt
  unfold spiral
  rw [if_neg hk_pos]
  dsimp only
  rw [hring, Nat.add_sub_cancel_left, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma spiral_ring_box {k : ℕ} (hk : 0 < k) :
    let r := (Nat.sqrt k + 1) / 2
    (-(r : ℤ) ≤ (spiral k).1 ∧ (spiral k).1 ≤ (r : ℤ) ∧
     -(r : ℤ) ≤ (spiral k).2 ∧ (spiral k).2 ≤ (r : ℤ)) ∧
    ((spiral k).1 = (r : ℤ) ∨ (spiral k).1 = -(r : ℤ) ∨
     (spiral k).2 = (r : ℤ) ∨ (spiral k).2 = -(r : ℤ)) := by
  obtain ⟨hr1, h1, _, ht⟩ := spiral_pos_bounds hk
  set r := (Nat.sqrt k + 1) / 2
  set t := k - (2 * r - 1) ^ 2
  have hk_eq : k = (2 * r - 1) ^ 2 + t := by omega
  by_cases hlt1 : t < 2 * r
  · rw [hk_eq, spiral_right hr1 hlt1]; dsimp only; exact ⟨by omega, Or.inl rfl⟩
  · by_cases hlt2 : t < 4 * r
    · rw [hk_eq, spiral_top hr1 (by omega) hlt2]; dsimp only; exact ⟨by omega, Or.inr (Or.inr (Or.inl rfl))⟩
    · by_cases hlt3 : t < 6 * r
      · rw [hk_eq, spiral_left hr1 (by omega) hlt3]; dsimp only; exact ⟨by omega, Or.inr (Or.inl rfl)⟩
      · rw [hk_eq, spiral_bot hr1 (by omega) ht]; dsimp only; exact ⟨by omega, Or.inr (Or.inr (Or.inr rfl))⟩

lemma spiral_injective : Function.Injective spiral := by
  intro k₁ k₂ h
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
    · rfl
    · obtain ⟨_, hface⟩ := spiral_ring_box hk₂
      obtain ⟨hr2, _, _, _⟩ := spiral_pos_bounds hk₂
      rw [← h] at hface
      simp [spiral] at hface
      omega
  · rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
    · obtain ⟨_, hface⟩ := spiral_ring_box hk₁
      obtain ⟨hr1, _, _, _⟩ := spiral_pos_bounds hk₁
      rw [h] at hface
      simp [spiral] at hface
      omega
    · obtain ⟨hb1, hf1⟩ := spiral_ring_box hk₁
      obtain ⟨hb2, hf2⟩ := spiral_ring_box hk₂
      rw [h] at hb1 hf1
      have hreq : (Nat.sqrt k₁ + 1) / 2 = (Nat.sqrt k₂ + 1) / 2 := by
        rcases hf1 with h1 | h1 | h1 | h1 <;> rcases hf2 with h2 | h2 | h2 | h2 <;> omega
      obtain ⟨hr1, h1a, _, ht1⟩ := spiral_pos_bounds hk₁
      obtain ⟨hr2, h2a, _, ht2⟩ := spiral_pos_bounds hk₂
      set r := (Nat.sqrt k₁ + 1) / 2
      set t₁ := k₁ - (2 * r - 1) ^ 2
      set t₂ := k₂ - (2 * r - 1) ^ 2
      have hk1_eq : k₁ = (2 * r - 1) ^ 2 + t₁ := by omega
      have hk2_eq : k₂ = (2 * r - 1) ^ 2 + t₂ := by
        rw [← hreq] at h2a; omega
      have ht2' : t₂ < 8 * r := by rw [← hreq] at ht2; exact ht2
      have hcoord : spiral ((2 * r - 1) ^ 2 + t₁) = spiral ((2 * r - 1) ^ 2 + t₂) := by
        rw [← hk1_eq, ← hk2_eq]; exact h
      suffices t₁ = t₂ by omega
      by_cases a1 : t₁ < 2 * r <;> by_cases a2 : t₂ < 2 * r
      · rw [spiral_right hr1 a1, spiral_right hr1 a2] at hcoord; simp at hcoord; omega
      · by_cases b2 : t₂ < 4 * r
        · rw [spiral_right hr1 a1, spiral_top hr1 (by omega) b2] at hcoord; simp at hcoord; omega
        · by_cases c2 : t₂ < 6 * r
          · rw [spiral_right hr1 a1, spiral_left hr1 (by omega) c2] at hcoord; simp at hcoord; omega
          · rw [spiral_right hr1 a1, spiral_bot hr1 (by omega) ht2'] at hcoord; simp at hcoord; omega
      · by_cases b1 : t₁ < 4 * r
        · rw [spiral_top hr1 (by omega) b1, spiral_right hr1 a2] at hcoord; simp at hcoord; omega
        · by_cases c1 : t₁ < 6 * r
          · rw [spiral_left hr1 (by omega) c1, spiral_right hr1 a2] at hcoord; simp at hcoord; omega
          · rw [spiral_bot hr1 (by omega) ht1, spiral_right hr1 a2] at hcoord; simp at hcoord; omega
      · by_cases b1 : t₁ < 4 * r <;> by_cases b2 : t₂ < 4 * r
        · rw [spiral_top hr1 (by omega) b1, spiral_top hr1 (by omega) b2] at hcoord; simp at hcoord; omega
        · by_cases c2 : t₂ < 6 * r
          · rw [spiral_top hr1 (by omega) b1, spiral_left hr1 (by omega) c2] at hcoord; simp at hcoord; omega
          · rw [spiral_top hr1 (by omega) b1, spiral_bot hr1 (by omega) ht2'] at hcoord; simp at hcoord; omega
        · by_cases c1 : t₁ < 6 * r
          · rw [spiral_left hr1 (by omega) c1, spiral_top hr1 (by omega) b2] at hcoord; simp at hcoord; omega
          · rw [spiral_bot hr1 (by omega) ht1, spiral_top hr1 (by omega) b2] at hcoord; simp at hcoord; omega
        · by_cases c1 : t₁ < 6 * r <;> by_cases c2 : t₂ < 6 * r
          · rw [spiral_left hr1 (by omega) c1, spiral_left hr1 (by omega) c2] at hcoord; simp at hcoord; omega
          · rw [spiral_left hr1 (by omega) c1, spiral_bot hr1 (by omega) ht2'] at hcoord; simp at hcoord; omega
          · rw [spiral_bot hr1 (by omega) ht1, spiral_left hr1 (by omega) c2] at hcoord; simp at hcoord; omega
          · rw [spiral_bot hr1 (by omega) ht1, spiral_bot hr1 (by omega) ht2'] at hcoord; simp at hcoord; omega

lemma spiral_lt_bounds {k r₀ t₀ : ℕ} (hr₀ : 1 ≤ r₀) (ht₀ : t₀ < 8 * r₀)
    (hk : k < (2 * r₀ - 1) ^ 2 + t₀) :
    let x := (spiral k).1
    let y := (spiral k).2
    (-(r₀ : ℤ) ≤ x ∧ x ≤ (r₀ : ℤ) ∧ -(r₀ : ℤ) ≤ y ∧ y ≤ (r₀ : ℤ)) ∧
    ((-(r₀ : ℤ) + 1 ≤ x ∧ x ≤ (r₀ : ℤ) - 1 ∧ -(r₀ : ℤ) + 1 ≤ y ∧ y ≤ (r₀ : ℤ) - 1) ∨
      ∃ t < t₀,
        (t < 2 * r₀ ∧ x = (r₀ : ℤ) ∧ y = -(r₀ : ℤ) + 1 + (t : ℤ)) ∨
        (2 * r₀ ≤ t ∧ t < 4 * r₀ ∧ x = 3 * (r₀ : ℤ) - 1 - (t : ℤ) ∧ y = (r₀ : ℤ)) ∨
        (4 * r₀ ≤ t ∧ t < 6 * r₀ ∧ x = -(r₀ : ℤ) ∧ y = 5 * (r₀ : ℤ) - 1 - (t : ℤ)) ∨
        (6 * r₀ ≤ t ∧ t < 8 * r₀ ∧ x = -7 * (r₀ : ℤ) + 1 + (t : ℤ) ∧ y = -(r₀ : ℤ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [spiral, ↓reduceIte]
    exact ⟨by omega, Or.inl (by omega)⟩
  · obtain ⟨hr1, h1, h2, ht⟩ := spiral_pos_bounds hkpos
    obtain ⟨hb, _⟩ := spiral_ring_box hkpos
    set r := (Nat.sqrt k + 1) / 2
    set t := k - (2 * r - 1) ^ 2
    have hr_le : r ≤ r₀ := by
      by_contra hgt
      have hge : r₀ + 1 ≤ r := by omega
      have hsq : (2 * r₀ + 1) ^ 2 ≤ (2 * r - 1) ^ 2 := by
        have : 2 * r₀ + 1 ≤ 2 * r - 1 := by omega
        exact Nat.pow_le_pow_left this 2
      have hdiff := ring_sq_diff hr₀
      omega
    have hbox : -(r₀ : ℤ) ≤ (spiral k).1 ∧ (spiral k).1 ≤ (r₀ : ℤ) ∧
        -(r₀ : ℤ) ≤ (spiral k).2 ∧ (spiral k).2 ≤ (r₀ : ℤ) := by omega
    refine ⟨hbox, ?_⟩
    rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
    · left; omega
    · right
      have hk_eq : k = (2 * r₀ - 1) ^ 2 + t := by rw [← hr_eq]; omega
      have ht_lt : t < t₀ := by omega
      refine ⟨t, ht_lt, ?_⟩
      by_cases a : t < 2 * r₀
      · left; rw [hk_eq, spiral_right hr₀ a]; exact ⟨a, rfl, rfl⟩
      · by_cases b : t < 4 * r₀
        · right; left; rw [hk_eq, spiral_top hr₀ (by omega) b]; exact ⟨by omega, b, rfl, rfl⟩
        · by_cases c : t < 6 * r₀
          · right; right; left; rw [hk_eq, spiral_left hr₀ (by omega) c]; exact ⟨by omega, c, rfl, rfl⟩
          · right; right; right
            rw [hk_eq, spiral_bot hr₀ (by omega) (by omega)]
            exact ⟨by omega, by omega, rfl, rfl⟩

/-! ### 2. Explicit closed formulas for Black `B` and Red `R` -/

def B (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 2
  else
    let m := (n - 2) / 4
    match n % 4 with
    | 2 => (4 * m + 3) ^ 2 + (10 * m + 9)
    | 3 => (4 * m + 5) ^ 2 + (2 * m + 3)
    | 0 => (4 * m + 5) ^ 2 + (10 * m + 13)
    | _ => (4 * m + 7) ^ 2 + (2 * m + 3)

def R (n : ℕ) : ℕ :=
  let m := n / 4
  match n % 4 with
  | 0 => if m = 0 then 9 else (4 * (m - 1) + 5) ^ 2 + (14 * (m - 1) + 22)
  | 1 => (4 * m + 3) ^ 2 + (6 * m + 6)
  | 2 => (4 * m + 3) ^ 2 + (14 * m + 12)
  | _ => (4 * m + 5) ^ 2 + (6 * m + 6)

lemma B_0 : B 0 = 0 := rfl
lemma B_1 : B 1 = 2 := rfl

lemma B_4m2 (m : ℕ) : B (4 * m + 2) = (4 * m + 3) ^ 2 + (10 * m + 9) := by
  unfold B
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (4 * m + 2 - 2) / 4 = m := by omega
  have h2 : (4 * m + 2) % 4 = 2 := by omega
  simp only [h1, h2]

lemma B_4m3 (m : ℕ) : B (4 * m + 3) = (4 * m + 5) ^ 2 + (2 * m + 3) := by
  unfold B
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (4 * m + 3 - 2) / 4 = m := by omega
  have h2 : (4 * m + 3) % 4 = 3 := by omega
  simp only [h1, h2]

lemma B_4m4 (m : ℕ) : B (4 * m + 4) = (4 * m + 5) ^ 2 + (10 * m + 13) := by
  unfold B
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (4 * m + 4 - 2) / 4 = m := by omega
  have h2 : (4 * m + 4) % 4 = 0 := by omega
  simp only [h1, h2]

lemma B_4m5 (m : ℕ) : B (4 * m + 5) = (4 * m + 7) ^ 2 + (2 * m + 3) := by
  unfold B
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (4 * m + 5 - 2) / 4 = m := by omega
  have h2 : (4 * m + 5) % 4 = 1 := by omega
  simp only [h1, h2]

lemma R_0 : R 0 = 9 := rfl

lemma R_4m0_pos (m : ℕ) : R (4 * (m + 1)) = (4 * m + 5) ^ 2 + (14 * m + 22) := by
  unfold R
  have h1 : (4 * (m + 1)) / 4 = m + 1 := by omega
  have h2 : (4 * (m + 1)) % 4 = 0 := by omega
  simp only [h1, h2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]

lemma R_4m1 (m : ℕ) : R (4 * m + 1) = (4 * m + 3) ^ 2 + (6 * m + 6) := by
  unfold R
  have h1 : (4 * m + 1) / 4 = m := by omega
  have h2 : (4 * m + 1) % 4 = 1 := by omega
  simp only [h1, h2]

lemma R_4m2 (m : ℕ) : R (4 * m + 2) = (4 * m + 3) ^ 2 + (14 * m + 12) := by
  unfold R
  have h1 : (4 * m + 2) / 4 = m := by omega
  have h2 : (4 * m + 2) % 4 = 2 := by omega
  simp only [h1, h2]

lemma R_4m3 (m : ℕ) : R (4 * m + 3) = (4 * m + 5) ^ 2 + (6 * m + 6) := by
  unfold R
  have h1 : (4 * m + 3) / 4 = m := by omega
  have h2 : (4 * m + 3) % 4 = 3 := by omega
  simp only [h1, h2]

/-! ### 3. Coordinates of `spiral (B n)` and `spiral (R n)` -/

lemma spiral_B_0 : spiral (B 0) = (0, 0) := by
  simp [B, spiral]

lemma spiral_B_1 : spiral (B 1) = (1, 1) := by
  have h := spiral_right (r := 1) (t := 1) (by omega) (by omega)
  simpa [B] using h

lemma spiral_B_4m2 (m : ℕ) : spiral (B (4 * m + 2)) = (-(2 * (m : ℤ) + 2), 0) := by
  rw [B_4m2]
  have h := spiral_left (r := 2 * m + 2) (t := 10 * m + 9) (by omega) (by omega) (by omega)
  have heq : 2 * (2 * m + 2) - 1 = 4 * m + 3 := by omega
  rw [heq] at h
  rw [h]; ext <;> push_cast <;> ring

lemma spiral_B_4m3 (m : ℕ) : spiral (B (4 * m + 3)) = (2 * (m : ℤ) + 3, 1) := by
  rw [B_4m3]
  have h := spiral_right (r := 2 * m + 3) (t := 2 * m + 3) (by omega) (by omega)
  have heq : 2 * (2 * m + 3) - 1 = 4 * m + 5 := by omega
  rw [heq] at h
  rw [h]; ext <;> push_cast <;> ring

lemma spiral_B_4m4 (m : ℕ) : spiral (B (4 * m + 4)) = (-(2 * (m : ℤ) + 3), 1) := by
  rw [B_4m4]
  have h := spiral_left (r := 2 * m + 3) (t := 10 * m + 13) (by omega) (by omega) (by omega)
  have heq : 2 * (2 * m + 3) - 1 = 4 * m + 5 := by omega
  rw [heq] at h
  rw [h]; ext <;> push_cast <;> ring

lemma spiral_B_4m5 (m : ℕ) : spiral (B (4 * m + 5)) = (2 * (m : ℤ) + 4, 0) := by
  rw [B_4m5]
  have h := spiral_right (r := 2 * m + 4) (t := 2 * m + 3) (by omega) (by omega)
  have heq : 2 * (2 * m + 4) - 1 = 4 * m + 7 := by omega
  rw [heq] at h
  rw [h]; ext <;> push_cast <;> ring

lemma spiral_R_0 : spiral (R 0) = (2, -1) := by
  have h := spiral_right (r := 2) (t := 0) (by omega) (by omega)
  simpa [R] using h

lemma spiral_R_4m0 (m : ℕ) : spiral (R (4 * m)) = (2, -(2 * (m : ℤ) + 1)) := by
  cases m with
  | zero => exact spiral_R_0
  | succ m =>
    rw [R_4m0_pos]
    have h := spiral_bot (r := 2 * m + 3) (t := 14 * m + 22) (by omega) (by omega) (by omega)
    have heq : 2 * (2 * m + 3) - 1 = 4 * m + 5 := by omega
    rw [heq] at h
    rw [h]; ext <;> push_cast <;> ring

lemma spiral_R_4m1 (m : ℕ) : spiral (R (4 * m + 1)) = (-1, 2 * (m : ℤ) + 2) := by
  rw [R_4m1]
  have h := spiral_top (r := 2 * m + 2) (t := 6 * m + 6) (by omega) (by omega) (by omega)
  have heq : 2 * (2 * m + 2) - 1 = 4 * m + 3 := by omega
  rw [heq] at h
  rw [h]; ext <;> push_cast <;> ring

lemma spiral_R_4m2 (m : ℕ) : spiral (R (4 * m + 2)) = (-1, -(2 * (m : ℤ) + 2)) := by
  rw [R_4m2]
  have h := spiral_bot (r := 2 * m + 2) (t := 14 * m + 12) (by omega) (by omega) (by omega)
  have heq : 2 * (2 * m + 2) - 1 = 4 * m + 3 := by omega
  rw [heq] at h
  rw [h]; ext <;> push_cast <;> ring

lemma spiral_R_4m3 (m : ℕ) : spiral (R (4 * m + 3)) = (2, 2 * (m : ℤ) + 3) := by
  rw [R_4m3]
  have h := spiral_top (r := 2 * m + 3) (t := 6 * m + 6) (by omega) (by omega) (by omega)
  have heq : 2 * (2 * m + 3) - 1 = 4 * m + 5 := by omega
  rw [heq] at h
  rw [h]; ext <;> push_cast <;> ring

/-! ### 4. Invariants, non-attack, and strict monotonicity -/

lemma B_invariants (n : ℕ) :
    let p := spiral (B n)
    p.1 ≠ -1 ∧ p.1 ≠ 2 ∧ (p.2 = 0 ∨ p.2 = 1) ∧ (p.1 + p.2) % 2 = 0 := by
  rcases n with _ | _ | k
  · rw [spiral_B_0]; omega
  · rw [spiral_B_1]; omega
  · obtain ⟨m, hk | hk | hk | hk⟩ : ∃ m, k = 4 * m ∨ k = 4 * m + 1 ∨ k = 4 * m + 2 ∨ k = 4 * m + 3 :=
      ⟨k / 4, by omega⟩
    · subst hk; rw [spiral_B_4m2]; simp; omega
    · subst hk; rw [spiral_B_4m3]; simp; omega
    · subst hk; rw [spiral_B_4m4]; simp; omega
    · subst hk; rw [spiral_B_4m5]; simp; omega

lemma R_invariants (n : ℕ) :
    let p := spiral (R n)
    (p.1 = -1 ∨ p.1 = 2) ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ (p.1 + p.2) % 2 = 1 := by
  obtain ⟨m, hn | hn | hn | hn⟩ : ∃ m, n = 4 * m ∨ n = 4 * m + 1 ∨ n = 4 * m + 2 ∨ n = 4 * m + 3 :=
    ⟨n / 4, by omega⟩
  · subst hn; rw [spiral_R_4m0]; simp; omega
  · subst hn; rw [spiral_R_4m1]; simp; omega
  · subst hn; rw [spiral_R_4m2]; simp; omega
  · subst hn; rw [spiral_R_4m3]; simp; omega

lemma not_attacks_B_R (i j : ℕ) : ¬ queenAttacks (spiral (B i)) (spiral (R j)) := by
  have hB := B_invariants i
  have hR := R_invariants j
  intro h
  unfold queenAttacks at h
  omega

lemma not_attacks_R_B (i j : ℕ) : ¬ queenAttacks (spiral (R i)) (spiral (B j)) := by
  intro h
  apply not_attacks_B_R j i
  unfold queenAttacks at h ⊢
  omega

lemma B_ne_R (i j : ℕ) : B i ≠ R j := by
  intro h
  apply not_attacks_B_R i j
  rw [h]
  left; rfl

lemma B_lt_succ (n : ℕ) : B n < B (n + 1) := by
  rcases n with _ | _ | k
  · simp [B]
  · simp [B]
  · obtain ⟨m, hk | hk | hk | hk⟩ : ∃ m, k = 4 * m ∨ k = 4 * m + 1 ∨ k = 4 * m + 2 ∨ k = 4 * m + 3 :=
      ⟨k / 4, by omega⟩
    · subst hk; rw [B_4m2, B_4m3]; nlinarith
    · subst hk; rw [B_4m3, B_4m4]; nlinarith
    · subst hk; rw [B_4m4, B_4m5]; nlinarith
    · subst hk
      have h1 : 4 * m + 3 + 2 + 1 = 4 * (m + 1) + 2 := by omega
      rw [B_4m5, h1, B_4m2]; nlinarith

lemma R_lt_succ (n : ℕ) : R n < R (n + 1) := by
  obtain ⟨m, hn | hn | hn | hn⟩ : ∃ m, n = 4 * m ∨ n = 4 * m + 1 ∨ n = 4 * m + 2 ∨ n = 4 * m + 3 :=
    ⟨n / 4, by omega⟩
  · subst hn
    cases m with
    | zero => simp [R]
    | succ m => rw [R_4m0_pos, R_4m1]; nlinarith
  · subst hn; rw [R_4m1, R_4m2]; nlinarith
  · subst hn; rw [R_4m2, R_4m3]; nlinarith
  · subst hn
    have h1 : 4 * m + 3 + 1 = 4 * (m + 1) := by omega
    rw [R_4m3, h1, R_4m0_pos]; nlinarith

lemma B_strictMono : StrictMono B := strictMono_nat_of_lt_succ B_lt_succ
lemma R_strictMono : StrictMono R := strictMono_nat_of_lt_succ R_lt_succ

/-! ### 5. Explicit witness lemmas for minimality -/

lemma red_covers_y {y : ℤ} {n : ℕ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hodd_lo : y % 2 ≠ 0 → -(((n + 3) / 4 : ℕ) : ℤ) * 2 + 1 ≤ y)
    (heven_hi : y % 2 = 0 → y ≤ (((n + 2) / 4 : ℕ) : ℤ) * 2)
    (heven_lo : y % 2 = 0 → -(((n + 1) / 4 : ℕ) : ℤ) * 2 ≤ y)
    (hodd_hi : y % 2 ≠ 0 → y ≤ ((n / 4 : ℕ) : ℤ) * 2 + 1) :
    ∃ j < n, (spiral (R j)).2 = y := by
  by_cases hneg : y < 0
  · by_cases hev : y % 2 = 0
    · set m : ℕ := Int.toNat ((-y) / 2 - 1)
      have hm : -(2 * (m : ℤ) + 2) = y := by omega
      have hj : 4 * m + 2 < n := by have := heven_lo hev; omega
      exact ⟨4 * m + 2, hj, by rw [spiral_R_4m2, hm]⟩
    · set m : ℕ := Int.toNat ((-y - 1) / 2)
      have hm : -(2 * (m : ℤ) + 1) = y := by omega
      have hj : 4 * m < n := by have := hodd_lo hev; omega
      exact ⟨4 * m, hj, by rw [spiral_R_4m0, hm]⟩
  · by_cases hev : y % 2 = 0
    · set m : ℕ := Int.toNat (y / 2 - 1)
      have hm : 2 * (m : ℤ) + 2 = y := by omega
      have hj : 4 * m + 1 < n := by have := heven_hi hev; omega
      exact ⟨4 * m + 1, hj, by rw [spiral_R_4m1, hm]⟩
    · set m : ℕ := Int.toNat ((y - 3) / 2)
      have hm : 2 * (m : ℤ) + 3 = y := by omega
      have hj : 4 * m + 3 < n := by have := hodd_hi hev; omega
      exact ⟨4 * m + 3, hj, by rw [spiral_R_4m3, hm]⟩

lemma black_covers_xy {x y : ℤ} {n : ℕ}
    (hx1 : x ≠ -1) (hx2 : x ≠ 2) (hy : y = 0 ∨ y = 1) (hpar : (x + y) % 2 = 0)
    (hn2 : 2 ≤ n)
    (heven_lo : x % 2 = 0 → -(((n + 1) / 4 : ℕ) : ℤ) * 2 ≤ x)
    (hodd_hi : x % 2 ≠ 0 → x ≤ ((n / 4 : ℕ) : ℤ) * 2 + 1)
    (hodd_lo : x % 2 ≠ 0 → -(((n - 1) / 4 : ℕ) : ℤ) * 2 - 1 ≤ x)
    (heven_hi : x % 2 = 0 → x ≤ (((n - 2) / 4 : ℕ) : ℤ) * 2 + 2) :
    ∃ i < n, spiral (B i) = (x, y) := by
  by_cases hx0 : x = 0
  · refine ⟨0, by omega, ?_⟩; rw [spiral_B_0]; ext <;> omega
  · by_cases hx1' : x = 1
    · refine ⟨1, by omega, ?_⟩; rw [spiral_B_1]; ext <;> omega
    · by_cases hneg : x < 0
      · by_cases hev : x % 2 = 0
        · set m : ℕ := Int.toNat ((-x) / 2 - 1)
          have hm : -(2 * (m : ℤ) + 2) = x := by omega
          have hi : 4 * m + 2 < n := by have := heven_lo hev; omega
          exact ⟨4 * m + 2, hi, by rw [spiral_B_4m2]; ext <;> omega⟩
        · set m : ℕ := Int.toNat ((-x - 3) / 2)
          have hm : -(2 * (m : ℤ) + 3) = x := by omega
          have hi : 4 * m + 4 < n := by have := hodd_lo hev; omega
          exact ⟨4 * m + 4, hi, by rw [spiral_B_4m4]; ext <;> omega⟩
      · by_cases hev : x % 2 = 0
        · set m : ℕ := Int.toNat (x / 2 - 2)
          have hm : 2 * (m : ℤ) + 4 = x := by omega
          have hi : 4 * m + 5 < n := by have := heven_hi hev; omega
          exact ⟨4 * m + 5, hi, by rw [spiral_B_4m5]; ext <;> omega⟩
        · set m : ℕ := Int.toNat ((x - 3) / 2)
          have hm : 2 * (m : ℤ) + 3 = x := by omega
          have hi : 4 * m + 3 < n := by have := hodd_hi hev; omega
          exact ⟨4 * m + 3, hi, by rw [spiral_B_4m3]; ext <;> omega⟩

lemma black_covers_x {x : ℤ} {n : ℕ}
    (hx1 : x ≠ -1) (hx2 : x ≠ 2) (hn1 : 1 ≤ n)
    (heven_lo : x % 2 = 0 → -(((n + 2) / 4 : ℕ) : ℤ) * 2 ≤ x)
    (hodd_hi : x % 2 ≠ 0 → x ≤ (((n + 1) / 4 : ℕ) : ℤ) * 2 + 1)
    (hodd_lo : x % 2 ≠ 0 → -((n / 4 : ℕ) : ℤ) * 2 - 1 ≤ x)
    (heven_hi : x % 2 = 0 → x ≤ (((n - 1) / 4 : ℕ) : ℤ) * 2 + 2) :
    ∃ i ≤ n, (spiral (B i)).1 = x := by
  have hy : ∃ y : ℤ, (y = 0 ∨ y = 1) ∧ (x + y) % 2 = 0 := by
    by_cases h : x % 2 = 0
    · exact ⟨0, Or.inl rfl, by omega⟩
    · exact ⟨1, Or.inr rfl, by omega⟩
  rcases hy with ⟨y, hy01, hpar⟩
  obtain ⟨i, hi, hxy⟩ := black_covers_xy (n := n + 1) hx1 hx2 hy01 hpar (by omega)
    (fun h => by simpa [Nat.add_assoc] using heven_lo h)
    (fun h => hodd_hi h)
    (fun h => by simpa using hodd_lo h)
    (fun h => by simpa [show n + 1 - 2 = n - 1 by omega] using heven_hi h)
  exact ⟨i, by omega, by rw [hxy]⟩

lemma red_covers_odd_sum {x y : ℤ} {n : ℕ} (hn6 : 6 ≤ n) (hpar : (x + y) % 2 = 1)
    (hlo : -(((n + 1) / 4 : ℕ) : ℤ) * 2 - 1 ≤ x + y)
    (hhi : x + y ≤ ((n / 4 : ℕ) : ℤ) * 2 + 3) :
    ∃ j < n, queenAttacks (x, y) (spiral (R j)) := by
  set s := x + y
  by_cases h1 : s = 1
  · refine ⟨0, by omega, ?_⟩
    rw [spiral_R_0]; right; right; left; simp; omega
  · by_cases hm1 : s = -1
    · refine ⟨4, by omega, ?_⟩
      have hR4 : spiral (R 4) = (2, -3) := by simpa using spiral_R_4m0 1
      rw [hR4]; right; right; left; simp; omega
    · by_cases h3 : s = 3
      · refine ⟨5, by omega, ?_⟩
        have hR5 : spiral (R 5) = (-1, 4) := by simpa using spiral_R_4m1 1
        rw [hR5]; right; right; left; simp; omega
      · by_cases hpos : 5 ≤ s
        · set m : ℕ := Int.toNat ((s - 5) / 2)
          have hm : 2 * (m : ℤ) + 5 = s := by omega
          have hj : 4 * m + 3 < n := by omega
          refine ⟨4 * m + 3, hj, ?_⟩
          rw [spiral_R_4m3]; right; right; left; simp; omega
        · set m : ℕ := Int.toNat ((-s - 3) / 2)
          have hm : -(2 * (m : ℤ) + 3) = s := by omega
          have hj : 4 * m + 2 < n := by omega
          refine ⟨4 * m + 2, hj, ?_⟩
          rw [spiral_R_4m2]; right; right; left; simp; omega

lemma red_covers_xy {x y : ℤ} {n : ℕ}
    (hx : x = -1 ∨ x = 2) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hpar : (x + y) % 2 = 1)
    (hodd_lo : y % 2 ≠ 0 → -(((n + 3) / 4 : ℕ) : ℤ) * 2 + 1 ≤ y)
    (heven_hi : y % 2 = 0 → y ≤ (((n + 2) / 4 : ℕ) : ℤ) * 2)
    (heven_lo : y % 2 = 0 → -(((n + 1) / 4 : ℕ) : ℤ) * 2 ≤ y)
    (hodd_hi : y % 2 ≠ 0 → y ≤ ((n / 4 : ℕ) : ℤ) * 2 + 1) :
    ∃ j < n, spiral (R j) = (x, y) := by
  by_cases hneg : y < 0
  · by_cases hev : y % 2 = 0
    · set m : ℕ := Int.toNat ((-y) / 2 - 1)
      have hm : -(2 * (m : ℤ) + 2) = y := by omega
      have hj : 4 * m + 2 < n := by have := heven_lo hev; omega
      exact ⟨4 * m + 2, hj, by rw [spiral_R_4m2]; ext <;> omega⟩
    · set m : ℕ := Int.toNat ((-y - 1) / 2)
      have hm : -(2 * (m : ℤ) + 1) = y := by omega
      have hj : 4 * m < n := by have := hodd_lo hev; omega
      exact ⟨4 * m, hj, by rw [spiral_R_4m0]; ext <;> omega⟩
  · by_cases hev : y % 2 = 0
    · set m : ℕ := Int.toNat (y / 2 - 1)
      have hm : 2 * (m : ℤ) + 2 = y := by omega
      have hj : 4 * m + 1 < n := by have := heven_hi hev; omega
      exact ⟨4 * m + 1, hj, by rw [spiral_R_4m1]; ext <;> omega⟩
    · set m : ℕ := Int.toNat ((y - 3) / 2)
      have hm : 2 * (m : ℤ) + 3 = y := by omega
      have hj : 4 * m + 3 < n := by have := hodd_hi hev; omega
      exact ⟨4 * m + 3, hj, by rw [spiral_R_4m3]; ext <;> omega⟩

lemma black_covers_even_diag {x y : ℤ} {n : ℕ} (hn4 : 4 ≤ n)
    (hx : x = -1 ∨ x = 2) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hpar : (x + y) % 2 = 0)
    (hx2_hi : x = 2 → y ≤ (((n + 6) / 4 : ℕ) : ℤ) * 2)
    (hx2_lo : x = 2 → -(((n + 6) / 4 : ℕ) : ℤ) * 2 ≤ y)
    (hxm1_hi : x = -1 → y ≤ ((n / 4 : ℕ) : ℤ) * 2 + 1)
    (hxm1_lo : x = -1 → -(((n + 1) / 4 : ℕ) : ℤ) * 2 - 1 ≤ y) :
    ∃ i ≤ n, queenAttacks (x, y) (spiral (B i)) := by
  rcases hx with rfl | rfl
  · by_cases hym1 : y = -1
    · refine ⟨0, by omega, ?_⟩
      rw [spiral_B_0]; right; right; right; simp; omega
    · by_cases hpos : 3 ≤ y
      · set m : ℕ := Int.toNat ((y - 3) / 2)
        have hm : 2 * (m : ℤ) + 3 = y := by omega
        have hi : 4 * m + 4 ≤ n := by have := hxm1_hi rfl; omega
        refine ⟨4 * m + 4, hi, ?_⟩
        rw [spiral_B_4m4]; right; right; right; simp; omega
      · set m : ℕ := Int.toNat ((-y - 3) / 2)
        have hm : -(2 * (m : ℤ) + 3) = y := by omega
        have hi : 4 * m + 3 ≤ n := by have := hxm1_lo rfl; omega
        refine ⟨4 * m + 3, hi, ?_⟩
        rw [spiral_B_4m3]; right; right; right; simp; omega
  · by_cases hym2 : y = -2
    · refine ⟨0, by omega, ?_⟩
      rw [spiral_B_0]; right; right; left; simp; omega
    · by_cases hpos : 2 ≤ y
      · by_cases hy2 : y = 2
        · refine ⟨0, by omega, ?_⟩
          rw [spiral_B_0]; right; right; right; simp; omega
        · set m : ℕ := Int.toNat (y / 2 - 2)
          have hm : 2 * (m : ℤ) + 4 = y := by omega
          have hi : 4 * m + 2 ≤ n := by have := hx2_hi rfl; omega
          refine ⟨4 * m + 2, hi, ?_⟩
          rw [spiral_B_4m2]; right; right; right; simp; omega
      · set m : ℕ := Int.toNat ((-y) / 2 - 2)
        have hm : -(2 * (m : ℤ) + 4) = y := by omega
        have hi : 4 * m + 2 ≤ n := by have := hx2_lo rfl; omega
        refine ⟨4 * m + 2, hi, ?_⟩
        rw [spiral_B_4m2]; right; right; left; simp; omega

/-! ### 6. Minimality for Black and Red turns -/

lemma black_small_xy {k n : ℕ} {x y : ℤ}
    (hkx : (spiral k).1 = x) (hky : (spiral k).2 = y)
    (hy01 : y = 0 ∨ y = 1) (hx2 : x ≠ 2) (hxm1 : x ≠ -1)
    (hxlo : -3 ≤ x) (hxhi : x ≤ 3) (hn2 : 2 ≤ n)
    (hB2 : x = -2 → y = 0 → 3 ≤ n)
    (hB3 : x = 3 → y = 1 → 4 ≤ n)
    (hB4 : x = -3 → y = 1 → 5 ≤ n)
    (hR2 : x = -3 → y = 0 → 3 ≤ n) :
    (∃ i < n, k = B i) ∨ (∃ j < n, queenAttacks (spiral k) (spiral (R j))) := by
  have hR0 : spiral (R 0) = (2, -1) := spiral_R_0
  have hR1 : spiral (R 1) = (-1, 2) := by simpa using spiral_R_4m1 0
  have hR2s : spiral (R 2) = (-1, -2) := by simpa using spiral_R_4m2 0
  have hB0s : spiral (B 0) = (0, 0) := spiral_B_0
  have hB1s : spiral (B 1) = (1, 1) := spiral_B_1
  have hB2s : spiral (B 2) = (-2, 0) := by simpa using spiral_B_4m2 0
  have hB3s : spiral (B 3) = (3, 1) := by simpa using spiral_B_4m3 0
  have hB4s : spiral (B 4) = (-3, 1) := by simpa using spiral_B_4m4 0
  rcases hy01 with rfl | rfl <;> interval_cases x
  · exact Or.inr ⟨2, by have := hR2 rfl rfl; omega, by rw [hR2s]; right; right; left; simp; omega⟩
  · exact Or.inl ⟨2, by have := hB2 rfl rfl; omega, spiral_injective (by rw [hB2s]; ext <;> assumption)⟩
  · exact absurd rfl hxm1
  · exact Or.inl ⟨0, by omega, spiral_injective (by rw [hB0s]; ext <;> assumption)⟩
  · exact Or.inr ⟨0, by omega, by rw [hR0]; right; right; left; simp; omega⟩
  · exact absurd rfl hx2
  · exact Or.inr ⟨0, by omega, by rw [hR0]; right; right; right; simp; omega⟩
  · exact Or.inl ⟨4, by have := hB4 rfl rfl; omega, spiral_injective (by rw [hB4s]; ext <;> assumption)⟩
  · exact Or.inr ⟨1, by omega, by rw [hR1]; right; right; right; simp; omega⟩
  · exact absurd rfl hxm1
  · exact Or.inr ⟨0, by omega, by rw [hR0]; right; right; left; simp; omega⟩
  · exact Or.inl ⟨1, by omega, spiral_injective (by rw [hB1s]; ext <;> assumption)⟩
  · exact absurd rfl hx2
  · exact Or.inl ⟨3, by have := hB3 rfl rfl; omega, spiral_injective (by rw [hB3s]; ext <;> assumption)⟩

lemma black_min_small {n k : ℕ} (hn : n < 6) (hk : k < B n) :
    (∃ i < n, k = B i) ∨ (∃ j < n, queenAttacks (spiral k) (spiral (R j))) := by
  have hR0 : spiral (R 0) = (2, -1) := spiral_R_0
  have hR1 : spiral (R 1) = (-1, 2) := by simpa using spiral_R_4m1 0
  have hR2 : spiral (R 2) = (-1, -2) := by simpa using spiral_R_4m2 0
  have hR3 : spiral (R 3) = (2, 3) := by simpa using spiral_R_4m3 0
  have hR4 : spiral (R 4) = (2, -3) := by simpa using spiral_R_4m0 1
  interval_cases n
  · simp [B] at hk
  · simp [B] at hk
    interval_cases k
    · exact Or.inl ⟨0, by omega, rfl⟩
    · right; refine ⟨0, by omega, ?_⟩
      have hs1 : spiral 1 = (1, 0) := by
        simpa using spiral_right (r := 1) (t := 0) (by omega) (by omega)
      rw [hs1, hR0]; right; right; left; simp
  · have hk' : k < (2 * 2 - 1) ^ 2 + 9 := by simpa [B] using hk
    obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2) (t₀ := 9) (by omega) (by omega) hk'
    set x := (spiral k).1
    set y := (spiral k).2
    have hy_lo : -1 ≤ y := by rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
    have hxy : y = 0 → -1 ≤ x := by
      intro hy0; rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
    clear hcases hk'
    by_cases hy : y = -1
    · exact Or.inr ⟨0, by omega, by rw [hR0]; right; left; exact hy⟩
    · by_cases hy2 : y = 2
      · exact Or.inr ⟨1, by omega, by rw [hR1]; right; left; exact hy2⟩
      · by_cases hx2 : x = 2
        · exact Or.inr ⟨0, by omega, by rw [hR0]; left; exact hx2⟩
        · by_cases hxm1 : x = -1
          · exact Or.inr ⟨1, by omega, by rw [hR1]; left; exact hxm1⟩
          · exact black_small_xy rfl rfl (by omega) hx2 hxm1 (by omega) (by omega) (by omega)
              (fun h1 h2 => by have := hxy h2; omega)
              (fun h1 _ => by omega) (fun h1 _ => by omega) (fun h1 _ => by omega)
  · have hk' : k < (2 * 3 - 1) ^ 2 + 3 := by simpa [B] using hk
    obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 3) (t₀ := 3) (by omega) (by omega) hk'
    set x := (spiral k).1
    set y := (spiral k).2
    have hbounds3 : -2 ≤ x ∧ x ≤ 3 ∧ -2 ≤ y ∧ y ≤ 2 ∧ (x = 3 → y ≤ 0) := by
      rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
    clear hcases hk'
    by_cases hy : y = -1
    · exact Or.inr ⟨0, by omega, by rw [hR0]; right; left; exact hy⟩
    · by_cases hy2 : y = 2
      · exact Or.inr ⟨1, by omega, by rw [hR1]; right; left; exact hy2⟩
      · by_cases hym2 : y = -2
        · exact Or.inr ⟨2, by omega, by rw [hR2]; right; left; exact hym2⟩
        · by_cases hx2 : x = 2
          · exact Or.inr ⟨0, by omega, by rw [hR0]; left; exact hx2⟩
          · by_cases hxm1 : x = -1
            · exact Or.inr ⟨1, by omega, by rw [hR1]; left; exact hxm1⟩
            · exact black_small_xy rfl rfl (by omega) hx2 hxm1 (by omega) (by omega) (by omega)
                (fun _ _ => by omega)
                (fun h1 h2 => by omega) (fun h1 _ => by omega) (fun h1 _ => by omega)
  · have hk' : k < (2 * 3 - 1) ^ 2 + 13 := by simpa [B] using hk
    obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 3) (t₀ := 13) (by omega) (by omega) hk'
    set x := (spiral k).1
    set y := (spiral k).2
    have hbounds4 : -3 ≤ x ∧ x ≤ 3 ∧ -2 ≤ y ∧ y ≤ 3 ∧ (x = -3 → 2 ≤ y) := by
      rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
    clear hcases hk'
    by_cases hy : y = -1
    · exact Or.inr ⟨0, by omega, by rw [hR0]; right; left; exact hy⟩
    · by_cases hy2 : y = 2
      · exact Or.inr ⟨1, by omega, by rw [hR1]; right; left; exact hy2⟩
      · by_cases hym2 : y = -2
        · exact Or.inr ⟨2, by omega, by rw [hR2]; right; left; exact hym2⟩
        · by_cases hy3 : y = 3
          · exact Or.inr ⟨3, by omega, by rw [hR3]; right; left; exact hy3⟩
          · by_cases hx2 : x = 2
            · exact Or.inr ⟨0, by omega, by rw [hR0]; left; exact hx2⟩
            · by_cases hxm1 : x = -1
              · exact Or.inr ⟨1, by omega, by rw [hR1]; left; exact hxm1⟩
              · exact black_small_xy rfl rfl (by omega) hx2 hxm1 (by omega) (by omega) (by omega)
                  (fun _ _ => by omega)
                  (fun _ _ => by omega) (fun h1 h2 => by omega) (fun h1 h2 => by omega)
  · have hk' : k < (2 * 4 - 1) ^ 2 + 3 := by simpa [B] using hk
    obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 4) (t₀ := 3) (by omega) (by omega) hk'
    set x := (spiral k).1
    set y := (spiral k).2
    have hbounds5 : -3 ≤ x ∧ x ≤ 4 ∧ -3 ≤ y ∧ y ≤ 3 ∧ (x = 4 → y ≤ -1) := by
      rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
    clear hcases hk'
    by_cases hy : y = -1
    · exact Or.inr ⟨0, by omega, by rw [hR0]; right; left; exact hy⟩
    · by_cases hy2 : y = 2
      · exact Or.inr ⟨1, by omega, by rw [hR1]; right; left; exact hy2⟩
      · by_cases hym2 : y = -2
        · exact Or.inr ⟨2, by omega, by rw [hR2]; right; left; exact hym2⟩
        · by_cases hy3 : y = 3
          · exact Or.inr ⟨3, by omega, by rw [hR3]; right; left; exact hy3⟩
          · by_cases hym3 : y = -3
            · exact Or.inr ⟨4, by omega, by rw [hR4]; right; left; exact hym3⟩
            · by_cases hx2 : x = 2
              · exact Or.inr ⟨0, by omega, by rw [hR0]; left; exact hx2⟩
              · by_cases hxm1 : x = -1
                · exact Or.inr ⟨1, by omega, by rw [hR1]; left; exact hxm1⟩
                · exact black_small_xy rfl rfl (by omega) hx2 hxm1 (by omega) (by omega) (by omega)
                    (fun _ _ => by omega)
                    (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)

lemma red_small_inner {k n : ℕ} {x y : ℤ}
    (hkx : (spiral k).1 = x) (hky : (spiral k).2 = y)
    (hxlo : -2 ≤ x) (hxhi : x ≤ 2) (hylo : -2 ≤ y) (hyhi : y ≤ 2) (hn1 : 1 ≤ n)
    (hB2 : x = -2 → 2 ≤ n)
    (hR1 : x = -1 → y = 2 → 2 ≤ n)
    (hR2 : x = -1 → y = -2 → 3 ≤ n) :
    (∃ j < n, k = R j) ∨ (∃ i ≤ n, queenAttacks (spiral k) (spiral (B i))) := by
  have hB0 : spiral (B 0) = (0, 0) := spiral_B_0
  have hB1 : spiral (B 1) = (1, 1) := spiral_B_1
  have hB2s : spiral (B 2) = (-2, 0) := by simpa using spiral_B_4m2 0
  have hR0 : spiral (R 0) = (2, -1) := spiral_R_0
  have hR1s : spiral (R 1) = (-1, 2) := by simpa using spiral_R_4m1 0
  have hR2s : spiral (R 2) = (-1, -2) := by simpa using spiral_R_4m2 0
  interval_cases x <;> interval_cases y
  all_goals first
    | exact Or.inr ⟨0, by omega, by rw [hB0]; unfold queenAttacks; simp; omega⟩
    | exact Or.inr ⟨1, by omega, by rw [hB1]; unfold queenAttacks; simp; omega⟩
    | exact Or.inr ⟨2, by have := hB2 rfl; omega, by rw [hB2s]; unfold queenAttacks; simp; omega⟩
    | exact Or.inl ⟨0, by omega, spiral_injective (by rw [hR0]; exact Prod.ext hkx hky)⟩
    | exact Or.inl ⟨1, by have := hR1 rfl rfl; omega, spiral_injective (by rw [hR1s]; exact Prod.ext hkx hky)⟩
    | exact Or.inl ⟨2, by have := hR2 rfl rfl; omega, spiral_injective (by rw [hR2s]; exact Prod.ext hkx hky)⟩

lemma red_min_small {n k : ℕ} (hn : n < 4) (hk : k < R n) :
    (∃ j < n, k = R j) ∨ (∃ i ≤ n, queenAttacks (spiral k) (spiral (B i))) := by
  have hB0 : spiral (B 0) = (0, 0) := spiral_B_0
  have hB3 : spiral (B 3) = (3, 1) := by simpa using spiral_B_4m3 0
  interval_cases n
  · have hk' : k < (2 * 2 - 1) ^ 2 + 0 := by simpa [R] using hk
    obtain ⟨_, hcases⟩ := spiral_lt_bounds (r₀ := 2) (t₀ := 0) (by omega) (by omega) hk'
    have hbox : -1 ≤ (spiral k).1 ∧ (spiral k).1 ≤ 1 ∧ -1 ≤ (spiral k).2 ∧ (spiral k).2 ≤ 1 := by
      rcases hcases with hlt | ⟨t, ht, _⟩ <;> omega
    right; refine ⟨0, by omega, ?_⟩
    rw [hB0]; unfold queenAttacks; simp; omega
  · have hk' : k < (2 * 2 - 1) ^ 2 + 6 := by simpa [R] using hk
    obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2) (t₀ := 6) (by omega) (by omega) hk'
    set x := (spiral k).1
    set y := (spiral k).2
    have hbox1 : -1 ≤ x ∧ x ≤ 2 ∧ -1 ≤ y ∧ y ≤ 2 ∧ (y = 2 → 0 ≤ x) := by
      rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
    exact red_small_inner rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun h => by omega) (fun h1 h2 => by omega) (fun _ h2 => by omega)
  · have hk' : k < (2 * 2 - 1) ^ 2 + 12 := by simpa [R] using hk
    obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2) (t₀ := 12) (by omega) (by omega) hk'
    set x := (spiral k).1
    set y := (spiral k).2
    have hbox2 : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 ∧ (y = -2 → x = -2) := by
      rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
    exact red_small_inner rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => by omega) (fun _ _ => by omega) (fun h1 h2 => by omega)
  · have hk' : k < (2 * 3 - 1) ^ 2 + 6 := by simpa [R] using hk
    obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 3) (t₀ := 6) (by omega) (by omega) hk'
    set x := (spiral k).1
    set y := (spiral k).2
    have hbox3 : x = 3 ∨ (-2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2) := by
      rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
    rcases hbox3 with hx3 | hinner
    · exact Or.inr ⟨3, by omega, by rw [hB3]; left; exact hx3⟩
    · exact red_small_inner rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)

lemma black_min (n k : ℕ) (hk : k < B n) :
    (∃ i < n, k = B i) ∨ (∃ j < n, queenAttacks (spiral k) (spiral (R j))) := by
  by_cases hn6 : n < 6
  · exact black_min_small hn6 hk
  have hn6' : 6 ≤ n := by omega
  generalize hkx : (spiral k).1 = x
  generalize hky : (spiral k).2 = y
  have hsp : spiral k = (x, y) := Prod.ext hkx hky
  have hbounds :
      (y % 2 ≠ 0 → -(((n + 3) / 4 : ℕ) : ℤ) * 2 + 1 ≤ y) ∧
      (y % 2 = 0 → y ≤ (((n + 2) / 4 : ℕ) : ℤ) * 2) ∧
      (y % 2 = 0 → -(((n + 1) / 4 : ℕ) : ℤ) * 2 ≤ y) ∧
      (y % 2 ≠ 0 → y ≤ ((n / 4 : ℕ) : ℤ) * 2 + 1) ∧
      ((y = 0 ∨ y = 1) →
        ((x + y) % 2 = 0 → x % 2 = 0 → -(((n + 1) / 4 : ℕ) : ℤ) * 2 ≤ x) ∧
        ((x + y) % 2 = 0 → x % 2 ≠ 0 → x ≤ ((n / 4 : ℕ) : ℤ) * 2 + 1) ∧
        ((x + y) % 2 = 0 → x % 2 ≠ 0 → -(((n - 1) / 4 : ℕ) : ℤ) * 2 - 1 ≤ x) ∧
        ((x + y) % 2 = 0 → x % 2 = 0 → x ≤ (((n - 2) / 4 : ℕ) : ℤ) * 2 + 2) ∧
        (-(((n + 1) / 4 : ℕ) : ℤ) * 2 - 1 ≤ x + y) ∧
        (x + y ≤ ((n / 4 : ℕ) : ℤ) * 2 + 3)) := by
    obtain ⟨m, hn_eq | hn_eq | hn_eq | hn_eq⟩ :
        ∃ m, n = 4 * m + 2 ∨ n = 4 * m + 3 ∨ n = 4 * m + 4 ∨ n = 4 * m + 5 :=
      ⟨(n - 2) / 4, by omega⟩
    · rw [hn_eq, B_4m2] at hk
      have heq : 4 * m + 3 = 2 * (2 * m + 2) - 1 := by omega
      rw [heq] at hk
      obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2 * m + 2) (t₀ := 10 * m + 9)
        (by omega) (by omega) hk
      rw [hkx, hky] at hbox hcases
      have hy_lo : -((2 * m + 1 : ℕ) : ℤ) ≤ y := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hxy : (y = 0 ∨ y = 1) → (y = 0 → -(2 * (m : ℤ) + 1) ≤ x) ∧ -(2 * (m : ℤ) + 2) ≤ x ∧ x ≤ 2 * (m : ℤ) + 2 := by
        intro hy01
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      clear hcases hk heq hsp hkx hky
      have ha : (n + 3) / 4 = m + 1 := by omega
      have hb : (n + 2) / 4 = m + 1 := by omega
      have hc : (n + 1) / 4 = m := by omega
      have hd : n / 4 = m := by omega
      have he : (n - 1) / 4 = m := by omega
      have hf : (n - 2) / 4 = m := by omega
      rw [ha, hb, hc, hd, he, hf]; clear ha hb hc hd he hf hn_eq hn6 hn6'
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun hy01 => ?_⟩
      obtain ⟨hx0, hxlo, hxhi⟩ := hxy hy01
      refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, by omega, by omega⟩
    · rw [hn_eq, B_4m3] at hk
      have heq : 4 * m + 5 = 2 * (2 * m + 3) - 1 := by omega
      rw [heq] at hk
      obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2 * m + 3) (t₀ := 2 * m + 3)
        (by omega) (by omega) hk
      rw [hkx, hky] at hbox hcases
      have hy_hi : y ≤ (2 * m + 2 : ℤ) := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hy_lo : -(2 * m + 2 : ℤ) ≤ y := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hxy : (y = 0 ∨ y = 1) → -(2 * (m : ℤ) + 2) ≤ x ∧ (y = 1 → x ≤ 2 * (m : ℤ) + 2) ∧ x ≤ 2 * (m : ℤ) + 3 := by
        intro hy01
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      clear hcases hk heq hsp hkx hky
      have ha : (n + 3) / 4 = m + 1 := by omega
      have hb : (n + 2) / 4 = m + 1 := by omega
      have hc : (n + 1) / 4 = m + 1 := by omega
      have hd : n / 4 = m := by omega
      have he : (n - 1) / 4 = m := by omega
      have hf : (n - 2) / 4 = m := by omega
      rw [ha, hb, hc, hd, he, hf]; clear ha hb hc hd he hf hn_eq hn6 hn6'
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun hy01 => ?_⟩
      obtain ⟨hxlo, hx1, hxhi⟩ := hxy hy01
      refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, by omega, by omega⟩
    · rw [hn_eq, B_4m4] at hk
      have heq : 4 * m + 5 = 2 * (2 * m + 3) - 1 := by omega
      rw [heq] at hk
      obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2 * m + 3) (t₀ := 10 * m + 13)
        (by omega) (by omega) hk
      rw [hkx, hky] at hbox hcases
      have hy_lo : -(2 * m + 2 : ℤ) ≤ y := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hxy : (y = 0 ∨ y = 1) → -(2 * (m : ℤ) + 2) ≤ x ∧ x ≤ 2 * (m : ℤ) + 3 := by
        intro hy01
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      clear hcases hk heq hsp hkx hky
      have ha : (n + 3) / 4 = m + 1 := by omega
      have hb : (n + 2) / 4 = m + 1 := by omega
      have hc : (n + 1) / 4 = m + 1 := by omega
      have hd : n / 4 = m + 1 := by omega
      have he : (n - 1) / 4 = m := by omega
      have hf : (n - 2) / 4 = m := by omega
      rw [ha, hb, hc, hd, he, hf]; clear ha hb hc hd he hf hn_eq hn6 hn6'
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun hy01 => ?_⟩
      have := hxy hy01
      refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, by omega, by omega⟩
    · rw [hn_eq, B_4m5] at hk
      have heq : 4 * m + 7 = 2 * (2 * m + 4) - 1 := by omega
      rw [heq] at hk
      obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2 * m + 4) (t₀ := 2 * m + 3)
        (by omega) (by omega) hk
      rw [hkx, hky] at hbox hcases
      have hy_hi : y ≤ (2 * m + 3 : ℤ) := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hy_lo : -(2 * m + 3 : ℤ) ≤ y := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hxy : (y = 0 ∨ y = 1) → -(2 * (m : ℤ) + 3) ≤ x ∧ x ≤ 2 * (m : ℤ) + 3 := by
        intro hy01
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      clear hcases hk heq hsp hkx hky
      have ha : (n + 3) / 4 = m + 2 := by omega
      have hb : (n + 2) / 4 = m + 1 := by omega
      have hc : (n + 1) / 4 = m + 1 := by omega
      have hd : n / 4 = m + 1 := by omega
      have he : (n - 1) / 4 = m + 1 := by omega
      have hf : (n - 2) / 4 = m := by omega
      rw [ha, hb, hc, hd, he, hf]; clear ha hb hc hd he hf hn_eq hn6 hn6'
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun hy01 => ?_⟩
      have := hxy hy01
      refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, by omega, by omega⟩
  obtain ⟨hodd_lo, hev_hi, hev_lo, hodd_hi, hrow⟩ := hbounds
  by_cases hy01 : y = 0 ∨ y = 1
  · by_cases hx2 : x = 2
    · right; refine ⟨0, by omega, ?_⟩; rw [hsp, spiral_R_0]; left; exact hx2
    · by_cases hxm1 : x = -1
      · right; refine ⟨1, by omega, ?_⟩
        have hR1 : spiral (R 1) = (-1, 2) := by simpa using spiral_R_4m1 0
        rw [hsp, hR1]; left; exact hxm1
      · obtain ⟨hx_el, hx_oh, hx_ol, hx_eh, hs_lo, hs_hi⟩ := hrow hy01
        rcases Int.emod_two_eq_zero_or_one (x + y) with hpar | hpar
        · left
          obtain ⟨i, hi, hxy⟩ := black_covers_xy hxm1 hx2 hy01 hpar (by omega)
            (hx_el hpar) (hx_oh hpar) (hx_ol hpar) (hx_eh hpar)
          exact ⟨i, hi, spiral_injective (by rw [hsp, hxy])⟩
        · right
          rw [hsp]
          exact red_covers_odd_sum hn6' hpar hs_lo hs_hi
  · right
    have hy0 : y ≠ 0 := fun h => hy01 (Or.inl h)
    have hy1 : y ≠ 1 := fun h => hy01 (Or.inr h)
    obtain ⟨j, hj, hyj⟩ := red_covers_y (n := n) hy0 hy1 hodd_lo hev_hi hev_lo hodd_hi
    exact ⟨j, hj, by rw [hsp]; exact Or.inr (Or.inl hyj.symm)⟩

lemma red_min (n k : ℕ) (hk : k < R n) :
    (∃ j < n, k = R j) ∨ (∃ i ≤ n, queenAttacks (spiral k) (spiral (B i))) := by
  by_cases hn4 : n < 4
  · exact red_min_small hn4 hk
  have hn4' : 4 ≤ n := by omega
  generalize hkx : (spiral k).1 = x
  generalize hky : (spiral k).2 = y
  have hsp : spiral k = (x, y) := Prod.ext hkx hky
  have hbounds :
      (x % 2 = 0 → -(((n + 2) / 4 : ℕ) : ℤ) * 2 ≤ x) ∧
      (x % 2 ≠ 0 → x ≤ (((n + 1) / 4 : ℕ) : ℤ) * 2 + 1) ∧
      (x % 2 ≠ 0 → -((n / 4 : ℕ) : ℤ) * 2 - 1 ≤ x) ∧
      (x % 2 = 0 → x ≤ (((n - 1) / 4 : ℕ) : ℤ) * 2 + 2) ∧
      ((x = -1 ∨ x = 2) →
        (y % 2 ≠ 0 → (x + y) % 2 = 1 → -(((n + 3) / 4 : ℕ) : ℤ) * 2 + 1 ≤ y) ∧
        (y % 2 = 0 → (x + y) % 2 = 1 → y ≤ (((n + 2) / 4 : ℕ) : ℤ) * 2) ∧
        (y % 2 = 0 → -(((n + 1) / 4 : ℕ) : ℤ) * 2 ≤ y) ∧
        (y % 2 ≠ 0 → y ≤ ((n / 4 : ℕ) : ℤ) * 2 + 1) ∧
        (x = 2 → y ≤ (((n + 6) / 4 : ℕ) : ℤ) * 2) ∧
        (x = 2 → -(((n + 6) / 4 : ℕ) : ℤ) * 2 ≤ y) ∧
        (x = -1 → y % 2 ≠ 0 → y ≤ ((n / 4 : ℕ) : ℤ) * 2 + 1) ∧
        (x = -1 → y % 2 ≠ 0 → -(((n + 1) / 4 : ℕ) : ℤ) * 2 - 1 ≤ y)) := by
    obtain ⟨m, hn_eq | hn_eq | hn_eq | hn_eq⟩ :
        ∃ m, n = 4 * m ∨ n = 4 * m + 1 ∨ n = 4 * m + 2 ∨ n = 4 * m + 3 :=
      ⟨n / 4, by omega⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hn_eq, R_4m0_pos] at hk
      have heq : 4 * m' + 5 = 2 * (2 * m' + 3) - 1 := by omega
      rw [heq] at hk
      obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2 * m' + 3) (t₀ := 14 * m' + 22)
        (by omega) (by omega) hk
      rw [hkx, hky] at hbox hcases
      have hxy : (x = -1 ∨ x = 2) → (x = 2 → -(2 * (m' : ℤ) + 2) ≤ y) ∧ -(2 * (m' : ℤ) + 3) ≤ y ∧ y ≤ 2 * (m' : ℤ) + 3 := by
        intro hx
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      clear hcases hk heq hsp hkx hky
      have h1 : (n + 2) / 4 = m' + 1 := by omega
      have h2 : (n + 1) / 4 = m' + 1 := by omega
      have h3 : n / 4 = m' + 1 := by omega
      have h4 : (n - 1) / 4 = m' := by omega
      have h5 : (n + 3) / 4 = m' + 1 := by omega
      have h6 : (n + 6) / 4 = m' + 2 := by omega
      rw [h1, h2, h3, h4, h5, h6]; clear h1 h2 h3 h4 h5 h6 hn_eq hn4 hn4'
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun hx => ?_⟩
      have := hxy hx
      refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
    · rw [hn_eq, R_4m1] at hk
      have heq : 4 * m + 3 = 2 * (2 * m + 2) - 1 := by omega
      rw [heq] at hk
      obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2 * m + 2) (t₀ := 6 * m + 6)
        (by omega) (by omega) hk
      rw [hkx, hky] at hbox hcases
      have hx_lo : -(2 * (m : ℤ) + 1) ≤ x := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hy_lo : -(2 * (m : ℤ) + 1) ≤ y := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hxy : (x = -1 ∨ x = 2) → (x = -1 → y ≤ 2 * (m : ℤ) + 1) ∧ y ≤ 2 * (m : ℤ) + 2 := by
        intro hx
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      clear hcases hk heq hsp hkx hky
      have h1 : (n + 2) / 4 = m := by omega
      have h2 : (n + 1) / 4 = m := by omega
      have h3 : n / 4 = m := by omega
      have h4 : (n - 1) / 4 = m := by omega
      have h5 : (n + 3) / 4 = m + 1 := by omega
      have h6 : (n + 6) / 4 = m + 1 := by omega
      rw [h1, h2, h3, h4, h5, h6]; clear h1 h2 h3 h4 h5 h6 hn_eq hn4 hn4'
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun hx => ?_⟩
      have := hxy hx
      refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
    · rw [hn_eq, R_4m2] at hk
      have heq : 4 * m + 3 = 2 * (2 * m + 2) - 1 := by omega
      rw [heq] at hk
      obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2 * m + 2) (t₀ := 14 * m + 12)
        (by omega) (by omega) hk
      rw [hkx, hky] at hbox hcases
      have hxy : (x = -1 ∨ x = 2) → (x = -1 → -(2 * (m : ℤ) + 1) ≤ y) ∧ (x = 2 → -(2 * (m : ℤ) + 1) ≤ y) := by
        intro hx
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      clear hcases hk heq hsp hkx hky
      have h1 : (n + 2) / 4 = m + 1 := by omega
      have h2 : (n + 1) / 4 = m := by omega
      have h3 : n / 4 = m := by omega
      have h4 : (n - 1) / 4 = m := by omega
      have h5 : (n + 3) / 4 = m + 1 := by omega
      have h6 : (n + 6) / 4 = m + 2 := by omega
      rw [h1, h2, h3, h4, h5, h6]; clear h1 h2 h3 h4 h5 h6 hn_eq hn4 hn4'
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun hx => ?_⟩
      have := hxy hx
      refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
    · rw [hn_eq, R_4m3] at hk
      have heq : 4 * m + 5 = 2 * (2 * m + 3) - 1 := by omega
      rw [heq] at hk
      obtain ⟨hbox, hcases⟩ := spiral_lt_bounds (r₀ := 2 * m + 3) (t₀ := 6 * m + 6)
        (by omega) (by omega) hk
      rw [hkx, hky] at hbox hcases
      have hx_lo : -(2 * (m : ℤ) + 2) ≤ x := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hy_lo : -(2 * (m : ℤ) + 2) ≤ y := by
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      have hxy : (x = -1 ∨ x = 2) → (x = 2 → y ≤ 2 * (m : ℤ) + 2) ∧ (x = -1 → y ≤ 2 * (m : ℤ) + 2) := by
        intro hx
        rcases hcases with hlt | ⟨t, ht, h1 | h2 | h3 | h4⟩ <;> omega
      clear hcases hk heq hsp hkx hky
      have h1 : (n + 2) / 4 = m + 1 := by omega
      have h2 : (n + 1) / 4 = m + 1 := by omega
      have h3 : n / 4 = m := by omega
      have h4 : (n - 1) / 4 = m := by omega
      have h5 : (n + 3) / 4 = m + 1 := by omega
      have h6 : (n + 6) / 4 = m + 2 := by omega
      rw [h1, h2, h3, h4, h5, h6]; clear h1 h2 h3 h4 h5 h6 hn_eq hn4 hn4'
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun hx => ?_⟩
      have := hxy hx
      refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
  obtain ⟨hx_el, hx_oh, hx_ol, hx_eh, hcol⟩ := hbounds
  by_cases hx : x = -1 ∨ x = 2
  · by_cases hy0 : y = 0
    · right; refine ⟨0, by omega, ?_⟩; rw [hsp, spiral_B_0]; right; left; exact hy0
    · by_cases hy1 : y = 1
      · right; refine ⟨1, by omega, ?_⟩; rw [hsp, spiral_B_1]; right; left; exact hy1
      · obtain ⟨hy_ol, hy_eh, hy_el, hy_oh, hx2_hi, hx2_lo, hxm1_hi, hxm1_lo⟩ := hcol hx
        rcases Int.emod_two_eq_zero_or_one (x + y) with hpar | hpar
        · right
          rw [hsp]
          have hxm1_odd : x = -1 → y % 2 ≠ 0 := fun h => by rw [h] at hpar; omega
          exact black_covers_even_diag hn4' hx hy0 hy1 hpar
            hx2_hi hx2_lo
            (fun h => hxm1_hi h (hxm1_odd h))
            (fun h => hxm1_lo h (hxm1_odd h))
        · left
          obtain ⟨j, hj, hxy⟩ := red_covers_xy hx hy0 hy1 hpar
            (fun h => hy_ol h hpar) (fun h => hy_eh h hpar) hy_el hy_oh
          exact ⟨j, hj, spiral_injective (by rw [hsp, hxy])⟩
  · right
    have hxm1 : x ≠ -1 := fun h => hx (Or.inl h)
    have hx2 : x ≠ 2 := fun h => hx (Or.inr h)
    obtain ⟨i, hi, hxi⟩ := black_covers_x (n := n) hxm1 hx2 (by omega) hx_el hx_oh hx_ol hx_eh
    exact ⟨i, hi, by rw [hsp]; exact Or.inl hxi.symm⟩

/-! ### 7. Existence, uniqueness, and the A395348 recurrence -/

lemma BR_isGame : IsA395348Game B R := by
  constructor
  · intro n
    refine ⟨⟨fun i hi => ⟨(B_strictMono hi).ne', B_ne_R n i⟩, fun i _ => not_attacks_B_R n i⟩, ?_⟩
    intro k ⟨hocc, hatt⟩
    by_contra hlt
    have hlt' : k < B n := by omega
    rcases black_min n k hlt' with ⟨i, hi, rfl⟩ | ⟨j, hj, hq⟩
    · exact (hocc i hi).1 rfl
    · exact hatt j hj hq
  · intro n
    refine ⟨⟨fun i _ => (B_ne_R i n).symm, fun i hi => (R_strictMono hi).ne',
      fun i _ => not_attacks_R_B n i⟩, ?_⟩
    intro k ⟨hoccB, hoccR, hatt⟩
    by_contra hlt
    have hlt' : k < R n := by omega
    rcases red_min n k hlt' with ⟨j, hj, rfl⟩ | ⟨i, hi, hq⟩
    · exact hoccR j hj rfl
    · exact hatt i hi hq

lemma game_unique {black red : ℕ → ℕ} (h : IsA395348Game black red) :
    black = B ∧ red = R := by
  have hpoint : ∀ n : ℕ, black n = B n ∧ red n = R n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hB_set :
          {k : ℕ | (∀ i < n, k ≠ black i ∧ k ≠ red i) ∧
                   ∀ i < n, ¬ queenAttacks (spiral k) (spiral (red i))} =
          {k : ℕ | (∀ i < n, k ≠ B i ∧ k ≠ R i) ∧
                   ∀ i < n, ¬ queenAttacks (spiral k) (spiral (R i))} := by
        ext k
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have := ih i hi; rw [← this.1, ← this.2]; exact h1 i hi
        · have := ih i hi; rw [← this.2]; exact h2 i hi
        · have := ih i hi; rw [this.1, this.2]; exact h1 i hi
        · have := ih i hi; rw [this.2]; exact h2 i hi
      have hBn : black n = B n := by
        have h1 := h.1 n
        rw [hB_set] at h1
        exact h1.unique (BR_isGame.1 n)
      have hR_set :
          {k : ℕ | (∀ i ≤ n, k ≠ black i) ∧ (∀ i < n, k ≠ red i) ∧
                   ∀ i ≤ n, ¬ queenAttacks (spiral k) (spiral (black i))} =
          {k : ℕ | (∀ i ≤ n, k ≠ B i) ∧ (∀ i < n, k ≠ R i) ∧
                   ∀ i ≤ n, ¬ queenAttacks (spiral k) (spiral (B i))} := by
        have hBle : ∀ i ≤ n, black i = B i := by
          intro i hi
          rcases lt_or_eq_of_le hi with hlt | rfl
          · exact (ih i hlt).1
          · exact hBn
        ext k
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · rw [← hBle i hi]; exact h1 i hi
        · rw [← (ih i hi).2]; exact h2 i hi
        · rw [← hBle i hi]; exact h3 i hi
        · rw [hBle i hi]; exact h1 i hi
        · rw [(ih i hi).2]; exact h2 i hi
        · rw [hBle i hi]; exact h3 i hi
      have hRn : red n = R n := by
        have h1 := h.2 n
        rw [hR_set] at h1
        exact h1.unique (BR_isGame.2 n)
      exact ⟨hBn, hRn⟩
  exact ⟨funext fun n => (hpoint n).1, funext fun n => (hpoint n).2⟩

lemma B_recurrence (n : ℕ) (hn : 2 ≤ n) : B (n + 4) = B n + 8 * n + 34 := by
  obtain ⟨m, rfl | rfl | rfl | rfl⟩ :
      ∃ m, n = 4 * m + 2 ∨ n = 4 * m + 3 ∨ n = 4 * m + 4 ∨ n = 4 * m + 5 :=
    ⟨(n - 2) / 4, by omega⟩
  · have h1 : 4 * m + 2 + 4 = 4 * (m + 1) + 2 := by omega
    rw [h1, B_4m2, B_4m2]; zify; ring
  · have h1 : 4 * m + 3 + 4 = 4 * (m + 1) + 3 := by omega
    rw [h1, B_4m3, B_4m3]; zify; ring
  · have h1 : 4 * m + 4 + 4 = 4 * (m + 1) + 4 := by omega
    rw [h1, B_4m4, B_4m4]; zify; ring
  · have h1 : 4 * m + 5 + 4 = 4 * (m + 1) + 5 := by omega
    rw [h1, B_4m5, B_4m5]; zify; ring

lemma main_proof :
    (∃ black red : ℕ → ℕ, IsA395348Game black red) ∧
      ∀ black red : ℕ → ℕ, IsA395348Game black red →
        ∀ n : ℕ, 2 ≤ n → black (n + 4) = black n + 8 * n + 34 := by
  refine ⟨⟨B, R, BR_isGame⟩, ?_⟩
  intro black red h n hn
  obtain ⟨rfl, rfl⟩ := game_unique h
  exact B_recurrence n hn

end A395348Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a395348.main := A395348Proof.main_proof
