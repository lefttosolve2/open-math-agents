import OMAStatements.S_mo_467195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc0 hc1 hx0 hx1 h0 hle hgt n
  induction n with
  | zero =>
    have : ⌈x⌉ = 1 := by
      rw [Int.ceil_eq_iff]; constructor <;> norm_num <;> linarith
    simp [h0, this]
  | succ n ih =>
    set v : ℝ := x - n * c with hv
    set k : ℤ := ⌈v⌉ with hk
    have hk1 : (k : ℝ) - 1 < v := by have := Int.ceil_lt_add_one v; linarith
    have hk2 : v ≤ k := Int.le_ceil v
    set w : ℝ := v - k + 1 with hw
    have hw0 : 0 < w := by linarith
    have hw1 : w ≤ 1 := by linarith
    have e : x - ((n + 1 : ℕ) : ℝ) * c = v - c := by rw [hv]; push_cast; ring
    rw [e]
    rcases le_or_gt w c with h | h
    · have hu : u n ≤ c := by rw [ih]; exact h
      rw [hle n hu, ih]
      have : ⌈v - c⌉ = k - 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      rw [this]; push_cast; linarith
    · have hu : c < u n := by rw [ih]; exact h
      rw [hgt n hu, ih]
      have : ⌈v - c⌉ = k := by
        rw [Int.ceil_eq_iff]; constructor <;> linarith
      rw [this]; linarith
