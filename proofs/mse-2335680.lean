import OMAStatements.S_mse_2335680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2335680.main := by
  have hS : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have hg : Summable (fun n : ℕ => 2 * (1 / (n : ℝ) ^ ((3 : ℝ) / 2))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hg
  · exact one_div_nonneg.mpr (Finset.sum_nonneg (fun k _ => Real.sqrt_nonneg _))
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∑ k ∈ Finset.Icc (1 : ℕ) 0, Real.sqrt (k : ℝ) = 0 := by simp
      rw [h0, div_zero]
      positivity
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hss : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have hlow : (n : ℝ) * Real.sqrt n / 2 ≤ ∑ k ∈ Finset.Icc 1 n, Real.sqrt (k : ℝ) := by
      calc (n : ℝ) * Real.sqrt n / 2 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / Real.sqrt n := by
            rw [← Finset.sum_div, hS, le_div_iff₀ hsn]
            have e : (n : ℝ) * Real.sqrt n / 2 * Real.sqrt n = (n : ℝ) * n / 2 := by
              linear_combination ((n : ℝ) / 2) * hss
            rw [e]
            nlinarith
        _ ≤ ∑ k ∈ Finset.Icc 1 n, Real.sqrt (k : ℝ) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
            rw [div_le_iff₀ hsn]
            have hk := Real.mul_self_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
            have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkn) (Real.sqrt_nonneg (k : ℝ))
            linarith
    have hpos : 0 < (n : ℝ) * Real.sqrt n / 2 := div_pos (mul_pos hn0 hsn) two_pos
    have hr : (n : ℝ) ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one, Real.sqrt_eq_rpow]
    calc 1 / ∑ k ∈ Finset.Icc 1 n, Real.sqrt (k : ℝ) ≤ 1 / ((n : ℝ) * Real.sqrt n / 2) :=
          one_div_le_one_div_of_le hpos hlow
      _ = 2 * (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [hr]
          have h1 : (n : ℝ) ≠ 0 := hn0.ne'
          have h2 : Real.sqrt (n : ℝ) ≠ 0 := hsn.ne'
          first
          | (field_simp; done)
          | (field_simp; ring)
