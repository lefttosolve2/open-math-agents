import OMAStatements.S_mo_336378
import Mathlib

/-!
Apply the weak convergence to ε^2/(M+1): then dh^2 ≤ d₀ d₁ ≤ d₀ (M+1) < ε^2,
and since dh ≥ 0 this gives dh < ε.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d₀ d₁ dh M hM h₀ hh h₁ hint hweak ε hε
  obtain ⟨N, hN⟩ := hweak (ε ^ 2 / (M + 1)) (by positivity)
  refine ⟨N, fun i j hi hj => ?_⟩
  have h1 := hN i j hi hj
  have h2 : d₀ i j * (M + 1) < ε ^ 2 := by rwa [lt_div_iff₀ (by linarith)] at h1
  have h3 : d₀ i j * d₁ i j ≤ d₀ i j * (M + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [h₁ i j]) (h₀ i j)
  have h4 : dh i j ^ 2 < ε ^ 2 := by linarith [hint i j]
  nlinarith [hh i j]
