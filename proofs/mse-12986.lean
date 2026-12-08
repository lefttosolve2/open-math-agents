import OMAStatements.S_mse_12986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_12986.main := by
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
    intro n
    rw [div_le_one (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2k : Filter.Tendsto (fun k : ℕ => 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) Filter.tendsto_id
  have h2k1 : Filter.Tendsto (fun k : ℕ => 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) Filter.tendsto_id
  refine ⟨fun n => if Even n then 1 else 1 / ((n : ℝ) + 1) ^ 2, fun n => if Even n then 1 / ((n : ℝ) + 1) ^ 2 else 1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    split_ifs <;> positivity
  · intro n
    dsimp only
    split_ifs <;> positivity
  · intro h
    have ht := h.tendsto_atTop_zero.comp h2k
    have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) :=
      ht.congr (fun k => by simp [Function.comp, even_two_mul])
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  · intro h
    have ht := h.tendsto_atTop_zero.comp h2k1
    have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) :=
      ht.congr (fun k => by simp [Function.comp, Nat.even_add_one, even_two_mul])
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  · have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      push_cast at h
      exact h
    refine hs.congr (fun n => ?_)
    try beta_reduce
    split_ifs
    · exact (min_eq_right (hle n)).symm
    · exact (min_eq_left (hle n)).symm
