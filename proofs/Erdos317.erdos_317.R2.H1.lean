import OMAReductions.R_Erdos317_erdos_317_R2
import Mathlib

-- READY step Erdos317.erdos_317.R2.H1 | PR 116308 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos317_erdos_317_R2.H1 := by
  rintro ⟨C, hC⟩
  have hCpos : (0 : ℝ) < C := by
    obtain ⟨δ, -, h1, h2⟩ := hC 1 le_rfl
    have : (0 : ℚ) < C := lt_of_le_of_lt (by positivity) h2
    exact_mod_cast this
  refine ⟨C, hCpos, fun n hn => ?_⟩
  obtain ⟨δ, hδ, h1, h2⟩ := hC n hn
  refine ⟨δ, hδ, ?_⟩
  have h1' : (0 : ℝ) < |∑ k : Fin n, ((δ k : ℚ) : ℝ) / ((k : ℝ) + 1)| := by exact_mod_cast h1
  have h2' : (2 : ℝ) ^ n * |∑ k : Fin n, ((δ k : ℚ) : ℝ) / ((k : ℝ) + 1)| < C := by exact_mod_cast h2
  refine ⟨h1', ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  linarith
