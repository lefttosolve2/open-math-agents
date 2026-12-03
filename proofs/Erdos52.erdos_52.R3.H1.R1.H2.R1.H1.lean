import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H2_R1

/-! Recover the real exponent from the natural moment with reciprocal at most epsilon. -/

open Finset
open scoped Pointwise

private theorem square_half_power (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (x ^ ((k : ℝ) / 2)) ^ (2 : ℕ) = x ^ k := by
  rw [← Real.rpow_mul_natCast hx, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
    Real.rpow_natCast]

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1.H1 := by
  intro h ε hε _
  obtain ⟨m, hm⟩ := exists_nat_gt (max (3 : ℝ) (1 / ε))
  have hm3 : 3 ≤ m := by
    have := (le_max_left (3 : ℝ) (1 / ε)).trans hm.le
    exact_mod_cast this
  have hεm := (div_le_iff₀ hε).mp ((le_max_right (3 : ℝ) (1 / ε)).trans hm.le)
  obtain ⟨D, hD, hbound⟩ := h m hm3
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  refine ⟨(D : ℝ)⁻¹, inv_pos.mpr hDpos, ?_⟩
  intro A hpos hg hs he
  have hcard : 1 ≤ A.card := by
    by_contra! hsmall
    have hzero : A.card = 0 := by omega
    simp [card_eq_zero.mp hzero] at hg
  have hs' := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  have he' := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) he 2
  rw [← Nat.cast_ofNat (R := ℝ) (n := 3), square_half_power _ (Nat.cast_nonneg _)] at hs'
  rw [← Nat.cast_ofNat (R := ℝ) (n := 5), square_half_power _ (Nat.cast_nonneg _)] at he'
  have hp := hbound A hpos hg (by exact_mod_cast hs') (by exact_mod_cast he')
  have hp' : (A.card : ℝ) ^ (2 * m - 1) ≤ ((D : ℝ) * (A * A).card) ^ m := by
    exact_mod_cast hp
  rw [inv_mul_eq_div, div_le_iff₀ hDpos, mul_comm _ (D : ℝ)]
  apply le_of_pow_le_pow_left₀ (show m ≠ 0 by omega) (by positivity)
  refine le_trans ?_ hp'
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_natCast _ (2 * m - 1)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hcard)
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
  push_cast
  nlinarith
