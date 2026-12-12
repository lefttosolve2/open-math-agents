import OMAStatements.S_mse_839554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_839554.main := by
  intro f hf x₀ hx
  have hg : Continuous (fun x => f x - x) := hf.sub continuous_id
  have h0 : (0 : ℝ) ∈ Set.range (fun x => f x - x) := by
    rcases le_total (f x₀ - x₀) 0 with h | h
    · have hm := intermediate_value_univ x₀ (f x₀) hg
      exact hm ⟨h, by show (0 : ℝ) ≤ f (f x₀) - f x₀; linarith⟩
    · have hm := intermediate_value_univ (f x₀) x₀ hg
      exact hm ⟨by show f (f x₀) - f x₀ ≤ 0; linarith, h⟩
  obtain ⟨c, hc⟩ := h0
  refine ⟨c, ?_⟩
  have h2 : f c - c = 0 := hc
  linarith
