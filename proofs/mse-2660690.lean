import OMAStatements.S_mse_2660690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2660690.main := by
  intro x ⟨M, hM⟩ _ h
  have hmono : Monotone (fun k : ℕ => x (k + 1) - 2 * (1 / 2 : ℝ) ^ (k + 1)) := by
    apply monotone_nat_of_le_succ
    intro k
    have h1 := h (k + 1) (by omega)
    have e : (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2) ^ (k + 1) * (1 / 2) := pow_succ _ _
    have e2 : (1 : ℝ) / 2 ^ (k + 1) = (1 / 2) ^ (k + 1) := (one_div_pow _ _).symm
    rw [e2] at h1
    show x (k + 1) - 2 * (1 / 2 : ℝ) ^ (k + 1) ≤ x (k + 1 + 1) - 2 * (1 / 2 : ℝ) ^ (k + 1 + 1)
    rw [e]
    linarith
  have hbdd : BddAbove (Set.range (fun k : ℕ => x (k + 1) - 2 * (1 / 2 : ℝ) ^ (k + 1))) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : x (k + 1) ≤ M := hM ⟨k + 1, rfl⟩
    have hp : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
    show x (k + 1) - 2 * (1 / 2 : ℝ) ^ (k + 1) ≤ M
    linarith
  have hz := tendsto_atTop_ciSup hmono hbdd
  have hp : Filter.Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := h0.const_mul 2
    rw [mul_zero] at h2
    exact h2
  have hx1 := hz.add hp
  rw [add_zero] at hx1
  exact ⟨_, (Filter.tendsto_add_atTop_iff_nat 1).mp (hx1.congr fun k => sub_add_cancel _ _)⟩
