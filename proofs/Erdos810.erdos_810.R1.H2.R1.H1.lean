import OMAReductions.R_Erdos810_erdos_810_R1_H2_R1
import Mathlib

-- Step Erdos810.erdos_810.R1.H2.R1.H1: hypothesis H1 of reduction Erdos810.erdos_810.R1.H2.R1

/-!
Bridge. With `ε = 1 / C`, the bound `2 ^ (2 k) ≤ C |E|` reads `ε (2 ^ k) ^ 2 ≤ |E|` for `k ≥ K`.
-/

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos810_erdos_810_R1_H2_R1.H1
  rintro ⟨C, K, hC, h⟩
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / (C : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨G, color, hle, hcol⟩ := h k hk
  refine ⟨G, color, ?_, hcol⟩
  have hle' : ((2 ^ (2 * k) : ℕ) : ℝ) ≤ (C : ℝ) * (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast hle
  have hpow : ((2 ^ k : ℕ) : ℝ) ^ 2 = ((2 ^ (2 * k) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hpow, div_mul_eq_mul_div, one_mul, div_le_iff₀ hCpos]
  linarith
