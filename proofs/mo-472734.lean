import OMAStatements.S_mo_472734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472734.main := by
  intro K _ _
  have hM := NumberField.abs_discr_ge' K
  rw [Int.cast_abs] at hM
  have hr := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  set n := Module.finrank ℚ K with hn
  set r2 := NumberField.InfinitePlace.nrComplexPlaces K
  have hd : (1 : ℝ) ≤ |((NumberField.discr K : ℤ) : ℝ)| := by
    have h0 := NumberField.discr_ne_zero K
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hq : ((Real.pi / 4) ^ ((n : ℝ) / 2)) ^ 2 = (Real.pi / 4) ^ n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (Real.pi / 4) n]
    congr 1
    push_cast
    ring
  set X := ((n : ℝ) ^ n / (n.factorial : ℝ)) * (Real.pi / 4) ^ ((n : ℝ) / 2) with hX
  have h4 : (1 : ℝ) ≤ 4 / Real.pi := by
    rw [le_div_iff₀ hpi]
    linarith
  have hle : (4 / Real.pi) ^ (2 * r2) ≤ (4 / Real.pi) ^ n :=
    pow_le_pow_right₀ h4 (by omega)
  have hX2 : X ^ 2 ≤ |((NumberField.discr K : ℤ) : ℝ)| := by
    have heq : X ^ 2 = (n : ℝ) ^ (2 * n) / ((4 / Real.pi) ^ n * (n.factorial : ℝ) ^ 2) := by
      rw [hX, mul_pow, hq, div_pow (4 : ℝ) Real.pi n, div_pow (Real.pi) 4 n, pow_mul]
      field_simp
      ring
    rw [heq]
    refine le_trans ?_ hM
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  by_cases hX1 : X ≤ 1
  · linarith
  · have hX1' := not_le.mp hX1
    nlinarith
