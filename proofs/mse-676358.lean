import OMAStatements.S_mse_676358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_676358.main := by
  intro x y
  have hq : (16 : ℝ) ^ (-(1 : ℝ) / 4) = 1 / 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq2 : (16 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 4 := by
    rw [show -(1 : ℝ) / 2 = (-(1 : ℝ) / 4) * ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul_natCast (by norm_num), hq]
    norm_num
  have hinj : ∀ t : ℝ, (16 : ℝ) ^ t = 1 / 2 → t = -(1 : ℝ) / 4 := by
    intro t ht
    rcases lt_trichotomy t (-(1 : ℝ) / 4) with hlt | heq | hgt
    · have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 16) hlt
      rw [hq] at h1
      linarith
    · exact heq
    · have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 16) hgt
      rw [hq] at h1
      linarith
  constructor
  · intro h
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (16 : ℝ) ^ (x ^ 2 + y) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (16 : ℝ) ^ (y ^ 2 + x) := ⟨_, rfl⟩
    rw [← ha, ← hb] at h
    have hab : a * b = (16 : ℝ) ^ ((x ^ 2 + y) + (y ^ 2 + x)) := by
      rw [ha, hb, ← Real.rpow_add (by norm_num)]
    have hs : -(1 : ℝ) / 2 ≤ (x ^ 2 + y) + (y ^ 2 + x) := by
      nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (y + 1 / 2)]
    have hab' : 1 / 4 ≤ a * b := by
      rw [hab, ← hq2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
    have h1sq : (a + b) ^ 2 = 1 := by
      rw [h]
      norm_num
    have hsq : (a - b) ^ 2 ≤ 0 := by nlinarith
    have hd : a - b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hsq (sq_nonneg _))
    have hav : a = 1 / 2 := by linarith
    have hbv : b = 1 / 2 := by linarith
    have hp := hinj _ (by rw [← ha]; exact hav)
    have hq' := hinj _ (by rw [← hb]; exact hbv)
    have hsum : (x + 1 / 2) ^ 2 + (y + 1 / 2) ^ 2 = 0 := by linarith
    have hx2 : (x + 1 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (y + 1 / 2)]
    have hy2 : (y + 1 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (y + 1 / 2)]
    have hx := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx2
    have hy := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy2
    constructor
    · linarith
    · linarith
  · rintro ⟨rfl, rfl⟩
    have e : (-1 / 2 : ℝ) ^ 2 + -1 / 2 = -(1 : ℝ) / 4 := by norm_num
    rw [e, hq]
    norm_num
