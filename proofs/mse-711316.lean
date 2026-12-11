import OMAStatements.S_mse_711316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_711316.main := by
  intro f hf h02
  have hgc : ContinuousOn (fun x => f (x + 1) - f x) (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine hf.comp (continuous_add_right 1).continuousOn ?_
      intro x hx
      simp only [Set.mem_Icc] at hx ⊢
      constructor <;> linarith
    · refine hf.mono ?_
      intro x hx
      simp only [Set.mem_Icc] at hx ⊢
      constructor <;> linarith
  have hg1 : f (1 + 1) - f 1 = -(f (0 + 1) - f 0) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, zero_add, ← h02]
    ring
  have h0 : (0 : ℝ) ∈ (fun x => f (x + 1) - f x) '' Set.Icc 0 1 := by
    rcases le_total (f (0 + 1) - f 0) 0 with h | h
    · exact intermediate_value_Icc zero_le_one hgc ⟨h, by show (0 : ℝ) ≤ f (1 + 1) - f 1; linarith⟩
    · exact intermediate_value_Icc' zero_le_one hgc ⟨by show f (1 + 1) - f 1 ≤ 0; linarith, h⟩
  obtain ⟨x, hx, hx0⟩ := h0
  simp only [Set.mem_Icc] at hx
  refine ⟨x + 1, ⟨by linarith, by linarith⟩, x, ⟨hx.1, by linarith⟩, ?_, ?_⟩
  · rw [show x + 1 - x = 1 by ring, abs_one]
  · have h5 : f (x + 1) - f x = 0 := hx0
    linarith
