import OMAStatements.S_arxiv_1909_00459

open OMA.S_arxiv_1909_00459

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro hmain
  let e : ℝ := Real.exp 1
  have he_pos : 0 < e := Real.exp_pos 1
  have hspec := hmain 10 (by norm_num) e e (le_of_lt he_pos) (le_of_lt he_pos)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have hlt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    calc
      (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp (1 / 2)).symm
      _ < Real.log 2 := Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_half
  have hfe : f 10 e = 2 * e := by
    unfold f
    have hpl : Real.posLog e = 1 := by
      rw [Real.posLog_def]
      simp only [Pi.sup_apply, Pi.zero_apply, e, Real.log_exp]
      exact sup_eq_right.mpr (by norm_num)
    rw [hpl, Real.one_rpow]
    ring
  have hf2e : f 10 (e + e) = (1 + (1 + Real.log 2) ^ (10 : ℕ)) * (2 * e) := by
    unfold f
    have hsum : e + e = 2 * e := by ring
    have hpl : Real.posLog (e + e) = 1 + Real.log 2 := by
      rw [hsum, Real.posLog_def]
      simp only [Pi.sup_apply, Pi.zero_apply]
      rw [Real.log_mul (by norm_num) (ne_of_gt he_pos), Real.log_exp,
        sup_eq_right.mpr (by linarith)]
      ring
    rw [hpl, hsum]
    have hcast : (1 + Real.log 2) ^ (10 : ℝ) = (1 + Real.log 2) ^ (10 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (1 + Real.log 2) 10
    rw [hcast]
  have hrpow_log2 : Real.log 2 ^ (10 : ℝ) ≤ 1 := by
    have hcast : Real.log 2 ^ (10 : ℝ) = Real.log 2 ^ (10 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log 2) 10
    rw [hcast]
    exact pow_le_one₀ (le_of_lt hlog2_pos) (le_of_lt hlog2_lt_one)
  have hpow_big : (50 : ℝ) < (1 + Real.log 2) ^ (10 : ℕ) := by
    have h1 : ((3 / 2 : ℝ) ^ (10 : ℕ)) ≤ (1 + Real.log 2) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 10
    have h2 : (50 : ℝ) < (3 / 2 : ℝ) ^ (10 : ℕ) := by norm_num
    linarith
  rw [hfe, hf2e] at hspec
  nlinarith
