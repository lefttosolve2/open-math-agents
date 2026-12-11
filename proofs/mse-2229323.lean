import OMAStatements.S_mse_2229323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2229323.main := by
  intro f D hf p q hp hq hpq
  rw [Metric.uniformContinuousOn_iff] at hf
  rw [Metric.tendsto_atTop] at hpq ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hpq δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_abs] at h1 ⊢
  have h2 := h (p n) (hp n) (q n) (hq n) (by rwa [Real.dist_eq])
  rwa [Real.dist_eq] at h2
