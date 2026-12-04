import OMAStatements.S_mo_336378
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d₀ d₁ dh M hM h₀ hh h₁ hint hweak ε hε
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨N, hN⟩ := hweak (ε ^ 2 / (M + 1)) (by positivity)
  refine ⟨N, fun i j hi hj => ?_⟩
  have h1 := hN i j hi hj
  rw [lt_div_iff₀ hM1] at h1
  have h2 : dh i j ^ 2 < ε ^ 2 := by
    have h3 := hint i j
    have h4 := mul_le_mul_of_nonneg_left (h₁ i j) (h₀ i j)
    nlinarith [h₀ i j]
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [hh i j, mul_nonneg (sub_nonneg.mpr hcon) hε.le,
    mul_nonneg (sub_nonneg.mpr hcon) (hh i j)]
