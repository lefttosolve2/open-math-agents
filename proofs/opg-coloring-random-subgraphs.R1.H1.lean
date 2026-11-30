import OMAReductions.R_opg_coloring_random_subgraphs_R1
import Mathlib

-- READY step opg-coloring-random-subgraphs.R1.H1 | PR 116803 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_opg_coloring_random_subgraphs_R1.H1 := by
  rintro ⟨m, h⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun V _ _ G _ hG => ?_⟩
  have h0 := h V G hG
  set k : ℕ := G.chromaticNumber.toNat with hk
  set E := OMA.S_opg_coloring_random_subgraphs.expectedChromaticHalf G with hE
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with h' | h'
    · rw [h'] at h0; norm_num at h0
    · rw [h'] at h0; norm_num at h0
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk2)
  rw [div_lt_iff₀ hlog]
  calc 1 / ((m : ℝ) + 1) * (k : ℝ) < 1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) * (Real.log (k : ℝ) * E)) :=
        mul_lt_mul_of_pos_left h0 (by positivity)
    _ = E * Real.log (k : ℝ) := by field_simp
