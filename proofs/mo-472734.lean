import OMAStatements.S_mo_472734
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_472734.main := by
  intro K _ _
  set n := Module.finrank ℚ K with hn
  set r := NumberField.InfinitePlace.nrComplexPlaces K with hr
  have h := NumberField.abs_discr_ge' K
  rw [← hn, ← hr] at h
  have hrn : 2 * r ≤ n := by
    have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hpi : 0 < Real.pi / 4 := by positivity
  have hpi1 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  set A : ℝ := ((n : ℝ) ^ n / (n.factorial : ℝ)) * (Real.pi / 4) ^ ((n : ℝ) / 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hsq : ((Real.pi / 4) ^ ((n : ℝ) / 2)) ^ 2 = (Real.pi / 4) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
    norm_num
  have hpow : (Real.pi / 4) ^ n ≤ (Real.pi / 4) ^ (2 * r) := pow_le_pow_of_le_one hpi.le hpi1 hrn
  have hinv : (Real.pi / 4) ^ (2 * r) = 1 / (4 / Real.pi) ^ (2 * r) := by
    rw [one_div, ← inv_pow, inv_div]
  have hA2 : A ^ 2 ≤ |((NumberField.discr K : ℤ) : ℝ)| := by
    have e : A ^ 2 = (n : ℝ) ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * (Real.pi / 4) ^ n := by
      rw [hA, mul_pow, hsq, div_pow, ← pow_mul, mul_comm n 2]
    rw [e]
    refine le_trans ?_ (le_of_le_of_eq h (by push_cast; rfl))
    rw [hinv] at hpow
    calc (n : ℝ) ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * (Real.pi / 4) ^ n
        ≤ (n : ℝ) ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * (1 / (4 / Real.pi) ^ (2 * r)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (n : ℝ) ^ (2 * n) / ((4 / Real.pi) ^ (2 * r) * (n.factorial : ℝ) ^ 2) := by
          field_simp
  have hd1 : (1 : ℝ) ≤ |((NumberField.discr K : ℤ) : ℝ)| := by
    have := NumberField.discr_ne_zero K
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  rcases le_or_gt A 1 with hle | hgt
  · exact le_trans hle hd1
  · nlinarith
