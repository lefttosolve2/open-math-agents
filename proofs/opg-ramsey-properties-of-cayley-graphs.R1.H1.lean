import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R1
import Mathlib

-- Step opg-ramsey-properties-of-cayley-graphs.R1.H1
-- Credit: @faddat

/-! `2 ^ (log₂ n) ≤ n` and `log 2 > 1/2` give `log₂ n ≤ 2 log n`, so `c = 2 C` works. -/

namespace OMA.OpgRamseyStep

theorem lg (n : ℕ) (hn : n ≠ 0) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn
  have h2 : Real.log ((2 : ℝ) ^ (Nat.log 2 n)) ≤ Real.log n := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have hk : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hk (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]

end OMA.OpgRamseyStep

theorem OMA.solution : OMA.R_opg_ramsey_properties_of_cayley_graphs_R1.H1 := by
  unfold OMA.R_opg_ramsey_properties_of_cayley_graphs_R1.H1
  rintro ⟨C, hC⟩
  refine ⟨2 * (C : ℝ), ?_⟩
  intro G _ _ hG
  obtain ⟨S, hS, h1, h2⟩ := hC G hG
  have hl := OMA.OpgRamseyStep.lg (Fintype.card G) (by omega)
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  refine ⟨S, hS, fun t ht => ?_, fun t ht => ?_⟩
  · have h := h1 t ht
    have h' : (t.card : ℝ) ≤ C * (Nat.log 2 (Fintype.card G) : ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left hl hC0]
  · have h := h2 t ht
    have h' : (t.card : ℝ) ≤ C * (Nat.log 2 (Fintype.card G) : ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left hl hC0]
