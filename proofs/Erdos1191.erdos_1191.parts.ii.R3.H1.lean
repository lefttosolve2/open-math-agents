import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R3
import Mathlib

open Filter Real

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R3.H1 := by
  rintro ⟨A, hA, hS, c, k, N, hb⟩
  refine ⟨A, hA, hS, (c : ℝ) + 1, by positivity, ?_⟩
  have hk : k ≠ 0 := by
    rintro rfl
    have := hb (N + 1) (by omega)
    simp at this
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  set ε : ℝ := 1 / ((k : ℝ) * 2 ^ c) with hε
  have hε0 : 0 < ε := by positivity
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε0)
    (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  rw [eventually_atTop]
  refine ⟨max N 3, fun x hx => ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hNx : N ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9; linarith
  set L : ℕ := Nat.log 2 x with hLdef
  have hpowL : 2 ^ L ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL2 : (L : ℝ) ≤ 2 * Real.log x := by nlinarith
  have hn0 : (0 : ℝ) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) := Nat.cast_nonneg _
  have hb' : (x : ℝ) ≤ (k : ℝ) ^ 2 * ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * (L : ℝ) ^ (2 * c) := by
    exact_mod_cast hb x hNx
  have hLc : (L : ℝ) ^ (2 * c) ≤ (2 * Real.log x) ^ (2 * c) := pow_le_pow_left₀ hL0 hL2 _
  have hlogc0 : 0 ≤ Real.log x ^ c := pow_nonneg (by linarith) _
  set T : ℝ := (k : ℝ) * ((A ∩ Set.Icc 1 x).ncard : ℝ) * (2 ^ c * Real.log x ^ c) with hT
  have hT0 : 0 ≤ T := by
    rw [hT]; exact mul_nonneg (mul_nonneg hkR.le hn0) (mul_nonneg (by positivity) hlogc0)
  have hxT : (x : ℝ) ≤ T ^ 2 := by
    have e : T ^ 2 = (k : ℝ) ^ 2 * ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * (2 * Real.log x) ^ (2 * c) := by
      rw [hT]; ring
    rw [e]
    have hkn : 0 ≤ (k : ℝ) ^ 2 * ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 := by positivity
    exact le_trans hb' (mul_le_mul_of_nonneg_left hLc hkn)
  have hsq : Real.sqrt x ≤ T := Real.sqrt_le_iff.mpr ⟨hT0, hxT⟩
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  rw [← Real.sqrt_eq_rpow]
  have hpow : Real.log x ^ ((c : ℝ) + 1) = Real.log x ^ (c + 1) := by
    rw [← Real.rpow_natCast]; push_cast; ring_nf
  rw [hpow]
  have hεT : ε * T = ((A ∩ Set.Icc 1 x).ncard : ℝ) * Real.log x ^ c := by
    rw [hε, hT]; field_simp; try ring
  have h1 : ε * Real.sqrt x ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) * Real.log x ^ c := by
    rw [← hεT]; exact mul_le_mul_of_nonneg_left hsq hε0.le
  have h2 : ε ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / Real.sqrt x * Real.log x ^ c := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs0]; linarith
  have h3 : Real.log x ^ c ≤ Real.log x ^ (c + 1) := pow_le_pow_right₀ hlog1 (by omega)
  have h4 : 0 ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / Real.sqrt x := div_nonneg hn0 hs0.le
  exact le_trans h2 (mul_le_mul_of_nonneg_left h3 h4)
