import OMAStatements.S_mo_202645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx h
  have hq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int] at h
  push_cast at h
  have hdvd : (2 : ℤ) ^ (padicValInt 2 x) ∣ x := by
    have := padicValInt_dvd (p := 2) x
    exact_mod_cast this
  have hle : (2 : ℤ) ^ (padicValInt 2 x) ≤ |x| :=
    Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hdvd)
  have hle' : (2 : ℚ) ^ (padicValInt 2 x) ≤ |(x : ℚ)| := by
    have := (Int.cast_le (R := ℚ)).mpr hle
    push_cast at this
    exact this
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (-((padicValInt 2 x : ℕ) : ℤ)) := by positivity
  have hone : (2 : ℚ) ^ (padicValInt 2 x) * (2 : ℚ) ^ (-((padicValInt 2 x : ℕ) : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast]
    have : (2 : ℚ) ^ (padicValInt 2 x) ≠ 0 := by positivity
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hle' hpos.le]
