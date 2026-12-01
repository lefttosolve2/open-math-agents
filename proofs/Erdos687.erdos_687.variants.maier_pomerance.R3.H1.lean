import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R3
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨C, N₀, hb⟩ := hcore (m + 1) (Nat.succ_pos m)
  have hkR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hkε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    have := (div_lt_iff₀ hε).mp hm
    push_cast; nlinarith
  have hk1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hkR]; push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  refine Asymptotics.IsBigO.of_bound (8 * (C : ℝ)) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 3, fun x hx => ?_⟩
  have hN0 : N₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast le_trans (le_max_right _ _) hx
  have hxp : (0 : ℝ) < x := by linarith
  have hlog1 : 1 ≤ Real.log (x : ℝ) := by
    rw [Real.le_log_iff_exp_le hxp]
    have := Real.exp_one_lt_d9; linarith
  have hlogp : 0 < Real.log (x : ℝ) := by linarith
  set L : ℕ := Nat.log 2 x with hL
  have hpowL : 2 ^ L ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL2 : (L : ℝ) ≤ 2 * Real.log x := by nlinarith
  have hF0 : (0 : ℝ) ≤ (Erdos687.Y x : ℝ) := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ (x : ℝ) * Real.log x ^ (2 + ε) :=
    mul_nonneg hxp.le (Real.rpow_nonneg hlogp.le _)
  rw [Real.norm_of_nonneg hF0, Real.norm_of_nonneg hT0]
  set a : ℝ := 2 + 1 / ((m + 1 : ℕ) : ℝ) with ha
  have e : ((C : ℝ) * x * (L : ℝ) ^ a) ^ (m + 1) =
      (C : ℝ) ^ (m + 1) * (x : ℝ) ^ (m + 1) * (L : ℝ) ^ (2 * (m + 1) + 1) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ a), ← Real.rpow_mul hL0,
      ← Real.rpow_natCast (L : ℝ) (2 * (m + 1) + 1)]
    congr 2
    rw [ha]; push_cast; field_simp; try ring
  have hb' : (Erdos687.Y x : ℝ) ^ (m + 1) ≤
      (C : ℝ) ^ (m + 1) * (x : ℝ) ^ (m + 1) * (L : ℝ) ^ (2 * (m + 1) + 1) := by
    exact_mod_cast hb x hN0
  have hroot : (Erdos687.Y x : ℝ) ≤ (C : ℝ) * x * (L : ℝ) ^ a := by
    by_contra hlt
    push_neg at hlt
    have h2 := pow_lt_pow_left₀ hlt (by positivity) (by omega : m + 1 ≠ 0)
    rw [e] at h2
    linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hLa : (L : ℝ) ^ a ≤ (2 * Real.log x) ^ a := Real.rpow_le_rpow hL0 hL2 ha0
  have h2a : (2 : ℝ) ^ a ≤ 8 := by
    have : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [ha]; linarith)
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    linarith
  have hmono : Real.log x ^ a ≤ Real.log x ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [ha]; linarith)
  have hsplit : (2 * Real.log x) ^ a = (2 : ℝ) ^ a * Real.log x ^ a :=
    Real.mul_rpow (by norm_num) hlogp.le
  have hlx0 : 0 ≤ Real.log x ^ a := Real.rpow_nonneg hlogp.le _
  have hCx : (0 : ℝ) ≤ (C : ℝ) * x := by positivity
  calc (Erdos687.Y x : ℝ) ≤ (C : ℝ) * x * (L : ℝ) ^ a := hroot
    _ ≤ (C : ℝ) * x * ((2 : ℝ) ^ a * Real.log x ^ a) := by
        rw [← hsplit]; exact mul_le_mul_of_nonneg_left hLa hCx
    _ ≤ (C : ℝ) * x * (8 * Real.log x ^ (2 + ε)) := by
        apply mul_le_mul_of_nonneg_left _ hCx
        have := mul_le_mul h2a hmono hlx0 (by norm_num)
        exact this
    _ = 8 * (C : ℝ) * ((x : ℝ) * Real.log x ^ (2 + ε)) := by ring
