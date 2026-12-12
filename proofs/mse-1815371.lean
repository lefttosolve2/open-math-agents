import OMAStatements.S_mse_1815371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1815371.main := by
  have key : ∀ n : ℕ, 2 * Real.sqrt ((n : ℝ) + 1) - 2 ≤ ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt (k : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt n := by
    intro n
    induction n with
    | zero =>
      first
      | (simp; done)
      | (rw [Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num)]; simp)
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega)]
      obtain ⟨ih1, ih2⟩ := ih
      generalize ∑ i ∈ Finset.Icc 1 k, 1 / Real.sqrt (i : ℝ) = S at ih1 ih2 ⊢
      push_cast
      have ha : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have ha2 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hb2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      have hc2 : Real.sqrt ((k : ℝ) + 1 + 1) ^ 2 = (k : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
      have hb0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      have hc0 : 0 ≤ Real.sqrt ((k : ℝ) + 1 + 1) := Real.sqrt_nonneg _
      have u : 1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt ((k : ℝ) + 1) - 2 * Real.sqrt (k : ℝ) := by
        rw [div_le_iff₀ ha]
        nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))]
      have l : 2 * Real.sqrt ((k : ℝ) + 1 + 1) - 2 * Real.sqrt ((k : ℝ) + 1) ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
        rw [le_div_iff₀ ha]
        nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) + 1 + 1) - Real.sqrt ((k : ℝ) + 1))]
      constructor <;> linarith
  have hmain : ∀ n : ℕ, 1 ≤ n → 2 - 2 / Real.sqrt n ≤ (1 / Real.sqrt n) * ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k ∧
      (1 / Real.sqrt n) * ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k ≤ 2 := by
    intro n hn
    obtain ⟨h1, h2⟩ := key n
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hmono : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have e : (1 / Real.sqrt (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt (k : ℝ) = (∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt (k : ℝ)) / Real.sqrt n := by
      ring
    have e2 : 2 / Real.sqrt (n : ℝ) * Real.sqrt n = 2 := div_mul_cancel₀ 2 hs.ne'
    rw [e]
    constructor
    · rw [le_div_iff₀ hs]
      nlinarith [e2, h1, hmono]
    · rw [div_le_iff₀ hs]
      linarith
  have hsq : Filter.Tendsto (fun n : ℕ => Real.sqrt n) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr (fun b => ⟨⌈b ^ 2⌉₊, fun n hn => ?_⟩)
    have h1 : b ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    calc b ≤ |b| := le_abs_self b
      _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h1
  have h0 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq
  have h1 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) - 2 / Real.sqrt n) Filter.atTop (nhds (2 - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (hmain n hn).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (hmain n hn).2
