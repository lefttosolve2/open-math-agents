import OMAStatements.S_mse_2939848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2939848.main := by
  intro f hf x₁ x₂ x₃ x₄ h0 h12 h23 h34 e1 e2 e3 e4
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' h34.le (f := fun x => f x - x)
    ((hf.sub continuous_id).continuousOn)
    (show (0 : ℝ) ∈ Set.Icc ((fun x => f x - x) x₄) ((fun x => f x - x) x₃) by
      simp only [e3, e4, Set.mem_Icc]
      constructor <;> linarith)
  have hc0 : f c - c = 0 := hc
  have hc' : f c = c := by linarith
  exact ⟨c, by rw [hc', hc']⟩
