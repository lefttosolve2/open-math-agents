import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R48.H1.R1.H1.R1.H2
-/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1.H2 := by
  intro C s₀
  -- Pick s = max s₀ (4 * (Nat.log 2 (⌈Real.log N⌉₊ + 1) + 1)).
  -- Then 2^s ≥ (⌈log N⌉₊ + 1)^4, and s = O(log log N), so s + s^C << log_2 N for large N.
  have hlog_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_atTop : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hpow_o : Tendsto (fun u : ℝ => u ^ (C + 1) / Real.exp u) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (C + 1)
  have hcomp : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ (C + 1) / Real.log (N : ℝ)) atTop (nhds 0) := by
    have h1 := hpow_o.comp hll_atTop
    refine h1.congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 0] with N hpos
    simp [Real.exp_log hpos]
  let K : ℝ := (18 : ℝ) ^ (C + 1) * Real.log 2 + 1
  have hKpos : 0 < K := by positivity
  filter_upwards [hlog_atTop.eventually_gt_atTop (max 10 (2 ^ s₀ : ℝ)),
    hll_atTop.eventually_gt_atTop (max 2 (s₀ : ℝ)),
    hcomp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * K) by positivity))] with N hlog hll hsmall
  have hL_gt10 : (10 : ℝ) < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlog
  have hll_gt2 : (2 : ℝ) < Real.log (Real.log (N : ℝ)) := lt_of_le_of_lt (le_max_left _ _) hll
  have hll_gts0 : (s₀ : ℝ) < Real.log (Real.log (N : ℝ)) := lt_of_le_of_lt (le_max_right _ _) hll
  set a : ℕ := ⌈Real.log (N : ℝ)⌉₊ + 1
  set s : ℕ := max s₀ (4 * (Nat.log 2 a + 1))
  refine ⟨s, le_max_left _ _, ?_, ?_⟩
  · have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have h2 : a ^ 4 ≤ (2 ^ (Nat.log 2 a + 1)) ^ 4 := Nat.pow_le_pow_left h1.le 4
    have h3 : (2 ^ (Nat.log 2 a + 1)) ^ 4 = 2 ^ (4 * (Nat.log 2 a + 1)) := by rw [← pow_mul, mul_comm]
    have h4 : 2 ^ (4 * (Nat.log 2 a + 1)) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    exact h2.trans (h3 ▸ h4)
  · -- Bound s in terms of log(log N)
    have ha_le : (a : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hceil : (⌈Real.log (N : ℝ)⌉₊ : ℝ) < Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
      dsimp [a]; push_cast; linarith
    have hlog2a : (Nat.log 2 a : ℝ) ≤ 3 * Real.log (Real.log (N : ℝ)) := by
      have h2pow : (2 : ℝ) ^ Nat.log 2 a ≤ (a : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : a ≠ 0)
      have hlog_le : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log (a : ℝ) := by
        have h := Real.log_le_log (by positivity) h2pow
        rwa [Real.log_pow] at h
      have hloga : Real.log (a : ℝ) ≤ Real.log (Real.log (N : ℝ)) + Real.log 2 := by
        have h := Real.log_le_log (by positivity) ha_le
        rwa [Real.log_mul (by norm_num) (by linarith), add_comm] at h
      have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      have hlog2_le : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      nlinarith
    have hs_le : (s : ℝ) ≤ 18 * Real.log (Real.log (N : ℝ)) := by
      have h4 : (4 * (Nat.log 2 a + 1) : ℝ) ≤ 18 * Real.log (Real.log (N : ℝ)) := by linarith
      have hs0_le : (s₀ : ℝ) ≤ 18 * Real.log (Real.log (N : ℝ)) := by linarith
      have hcast : (s : ℝ) = max (s₀ : ℝ) ((4 * (Nat.log 2 a + 1) : ℕ) : ℝ) := by
        dsimp [s]; push_cast; rfl
      rw [hcast]
      exact max_le hs0_le (by push_cast; linarith)
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
      have : 4 ≤ s := le_trans (by omega) (le_max_right _ _)
      exact_mod_cast (by omega : 1 ≤ s)
    have hsum_le : ((s + s ^ C : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have hsC : (s : ℝ) + (s : ℝ) ^ C ≤ 2 * (s : ℝ) ^ (C + 1) := by
        have h1 : (s : ℝ) ≤ (s : ℝ) ^ (C + 1) := by
          simpa using pow_le_pow_right₀ hs1 (show 1 ≤ C + 1 by omega)
        have h2 : (s : ℝ) ^ C ≤ (s : ℝ) ^ (C + 1) := pow_le_pow_right₀ hs1 (by omega)
        linarith
      have hpow_le : (s : ℝ) ^ (C + 1) ≤ (18 : ℝ) ^ (C + 1) * (Real.log (Real.log (N : ℝ))) ^ (C + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hs_le _
      have hsmall' : (Real.log (Real.log (N : ℝ))) ^ (C + 1) < Real.log (N : ℝ) / (2 * K) := by
        have hLpos : 0 < Real.log (N : ℝ) := by linarith
        have := (div_lt_iff₀ hLpos).mp hsmall
        have heq : 1 / (2 * K) * Real.log (N : ℝ) = Real.log (N : ℝ) / (2 * K) := by ring
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hfinal : 2 * ((18 : ℝ) ^ (C + 1) * Real.log 2) * (Real.log (Real.log (N : ℝ))) ^ (C + 1) ≤ Real.log (N : ℝ) := by
        have h1 : (18 : ℝ) ^ (C + 1) * Real.log 2 ≤ K := by dsimp [K]; linarith
        have h2 : 2 * ((18 : ℝ) ^ (C + 1) * Real.log 2) * (Real.log (N : ℝ) / (2 * K)) ≤ Real.log (N : ℝ) := by
          have hK2 : (0 : ℝ) < 2 * K := by positivity
          rw [mul_div_assoc', div_le_iff₀ hK2]
          nlinarith
        have h3 : 2 * ((18 : ℝ) ^ (C + 1) * Real.log 2) * (Real.log (Real.log (N : ℝ))) ^ (C + 1) ≤
            2 * ((18 : ℝ) ^ (C + 1) * Real.log 2) * (Real.log (N : ℝ) / (2 * K)) :=
          mul_le_mul_of_nonneg_left hsmall'.le (by positivity)
        exact h3.trans h2
      push_cast
      nlinarith
    have hNpos : 0 < (N : ℝ) := by
      by_contra h0
      have hN0 : N = 0 := by
        have : (N : ℝ) ≤ 0 := by linarith
        have : N ≤ 0 := by exact_mod_cast this
        omega
      subst hN0; simp at hL_gt10; linarith
    have hexp_le : (2 : ℝ) ^ (s + s ^ C) ≤ (N : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ (s + s ^ C)) ≤ Real.log (N : ℝ) := by
        rw [Real.log_pow]
        exact hsum_le
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by positivity), Real.exp_log hNpos] at h2
    rw [← pow_add]
    exact_mod_cast hexp_le
