import OMAReductions.R_erdos_176_R2
import Mathlib

-- READY step erdos-176.R2.H1 | PR 116697 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_erdos_176_R2.H1 := by
  intro H c hc0 hc1
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / (1 - c))
  have h1c : 0 < 1 - c := by linarith
  have hm' : 1 ≤ (m : ℝ) * (1 - c) := by
    rw [div_le_iff₀ h1c] at hm; linarith
  have hcm : c * ((m : ℝ) + 2) ≤ (m : ℝ) + 1 := by nlinarith
  obtain ⟨C, hC1, hC⟩ := H m
  refine ⟨(C : ℝ), by exact_mod_cast hC1, ?_⟩
  intro k hk N hN f hf
  have hN' : C ^ k ≤ N := by exact_mod_cast hN
  obtain ⟨a, d, ha, hd, hb, hs⟩ := hC k hk N hN' f hf
  refine ⟨a, d, ha, hd, hb, ?_⟩
  have hs' : ((m : ℝ) + 1) * k ≤ ((m : ℝ) + 2) * |(((∑ i ∈ Finset.range k, f (a + i * d) : ℤ)) : ℝ)| := by
    have := (Int.cast_le (R := ℝ)).2 hs
    simpa [Int.cast_abs] using this
  have hm2 : 0 < (m : ℝ) + 2 := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  refine le_of_mul_le_mul_left ?_ hm2
  calc ((m : ℝ) + 2) * (c * k) = (c * ((m : ℝ) + 2)) * k := by ring
    _ ≤ ((m : ℝ) + 1) * k := mul_le_mul_of_nonneg_right hcm hk0
    _ ≤ _ := hs'
