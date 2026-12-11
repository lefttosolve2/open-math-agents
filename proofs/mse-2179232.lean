import OMAStatements.S_mse_2179232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2179232.main := by
  have hnn : ∀ N : ℕ, 0 ≤ ∏ n ∈ Finset.Icc 1 N, ((2 * (n : ℝ) - 1) / (2 * n)) := by
    intro N
    apply Finset.prod_nonneg
    intro n hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    apply div_nonneg <;> linarith
  have hb : ∀ N : ℕ, (∏ n ∈ Finset.Icc 1 N, ((2 * (n : ℝ) - 1) / (2 * n))) ^ 2 * (2 * N + 1) ≤ 1 := by
    intro N
    induction N with
    | zero =>
      rw [Finset.Icc_eq_empty_of_lt (by norm_num)]
      simp
    | succ N ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1), mul_pow, mul_assoc]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hx : ((2 * ((N + 1 : ℕ) : ℝ) - 1) / (2 * ((N + 1 : ℕ) : ℝ))) ^ 2 * (2 * ((N + 1 : ℕ) : ℝ) + 1) ≤ 2 * N + 1 := by
        push_cast
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      calc _ ≤ (∏ n ∈ Finset.Icc 1 N, ((2 * (n : ℝ) - 1) / (2 * n))) ^ 2 * (2 * N + 1) :=
            mul_le_mul_of_nonneg_left hx (sq_nonneg _)
        _ ≤ 1 := ih
  have hsq : Filter.Tendsto (fun N : ℕ => (∏ n ∈ Finset.Icc 1 N, ((2 * (n : ℝ) - 1) / (2 * n))) ^ 2)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun N => sq_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro N
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hb N, mul_nonneg (sq_nonneg (∏ n ∈ Finset.Icc 1 N, ((2 * (n : ℝ) - 1) / (2 * n)))) hN]
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_zero] at h
  refine h.congr (fun N => ?_)
  rw [Real.sqrt_sq (hnn N)]
