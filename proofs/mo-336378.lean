import OMAStatements.S_mo_336378
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d₀ d₁ dh M hM h₀ hh h₁ hint hweak ε hε
  have hM1 : (0:ℝ) < M + 1 := by linarith
  obtain ⟨N, hN⟩ := hweak (ε ^ 2 / (M + 1)) (by positivity)
  refine ⟨N, fun i j hi hj => ?_⟩
  have h0 := hN i j hi hj
  have k1 : d₀ i j * d₁ i j ≤ d₀ i j * M := mul_le_mul_of_nonneg_left (h₁ i j) (h₀ i j)
  have k2 : d₀ i j * M ≤ ε ^ 2 / (M + 1) * M := mul_le_mul_of_nonneg_right h0.le hM
  have k3 : ε ^ 2 / (M + 1) * M < ε ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hM1]; nlinarith [sq_pos_of_pos hε]
  have k4 : dh i j ^ 2 < ε ^ 2 := by linarith [hint i j]
  nlinarith [hh i j]
