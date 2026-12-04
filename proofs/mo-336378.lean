import OMAStatements.S_mo_336378
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d0 d1 dh M hM h0 hh h1 hint hweak ε hε
  obtain ⟨N, hN⟩ := hweak (ε ^ 2 / (M + 1)) (by positivity)
  refine ⟨N, fun i j hi hj => ?_⟩
  have hd0 := hN i j hi hj
  have hM1 : 0 < M + 1 := by linarith
  have hprod : d0 i j * d1 i j < ε ^ 2 := by
    have hle : d0 i j * d1 i j ≤ d0 i j * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [h1 i j]) (h0 i j)
    have hlt : d0 i j * (M + 1) < ε ^ 2 := by
      rwa [lt_div_iff₀ hM1] at hd0
    linarith
  have hsq : dh i j ^ 2 < ε ^ 2 := lt_of_le_of_lt (hint i j) hprod
  nlinarith [hh i j]
