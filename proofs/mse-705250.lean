import OMAStatements.S_mse_705250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_705250.main := by
  intro a ⟨M, hM⟩ h
  have hmono : Monotone (fun n => a n - 2 * (1 / 2 : ℝ) ^ n) := by
    apply monotone_nat_of_le_succ
    intro n
    have h1 := h n
    have e : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [one_div_pow]
    simp only [pow_succ]
    rw [e]
    linarith
  have hbdd : BddAbove (Set.range (fun n => a n - 2 * (1 / 2 : ℝ) ^ n)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h2 := (abs_le.1 (hM n)).2
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    simp only
    linarith
  have hL := tendsto_atTop_ciSup hmono hbdd
  have hz : Filter.Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
  refine ⟨(⨆ n, (a n - 2 * (1 / 2 : ℝ) ^ n)) + 2 * 0, ?_⟩
  refine (hL.add hz).congr (fun n => ?_)
  simp
