import OMAStatements.S_mo_297517
import Mathlib

open Metric

theorem OMA.solution : type_of% @OMA.S_mo_297517.main := by
  intro X Y _ _ _ _ f hf ε hε
  by_cases hX : Nonempty X
  swap
  · refine ⟨fun x => (hX ⟨x⟩).elim, 0, ?_, fun x => (hX ⟨x⟩).elim⟩
    intro x; exact (hX ⟨x⟩).elim
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  let rep : Set X → X := fun S => Classical.epsilon (· ∈ S)
  have hrep : ∀ x : X, rep (ball x δ) ∈ ball x δ := fun x =>
    Classical.epsilon_spec (p := (· ∈ ball x δ)) ⟨x, mem_ball_self hδ⟩
  let g : X → Y := fun x => f (rep (ball x δ))
  have hg1 : ∀ x y : X, dist x y < δ → g x = g y := by
    intro x y hxy
    have : ball x δ = ball y δ := by
      apply IsUltrametricDist.ball_eq_of_mem
      rw [mem_ball, dist_comm]; exact hxy
    simp only [g, this]
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (isCompact_range hf).isBounded
  refine ⟨g, (max C 0 / δ).toNNReal, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    by_cases h : dist x y < δ
    · rw [hg1 x y h]; simp
      positivity
    · rw [not_lt] at h
      have h1 : dist (g x) (g y) ≤ C := hC ⟨_, rfl⟩ ⟨_, rfl⟩
      rw [Real.coe_toNNReal _ (by positivity)]
      calc dist (g x) (g y) ≤ max C 0 := h1.trans (le_max_left _ _)
        _ = max C 0 / δ * δ := by field_simp
        _ ≤ max C 0 / δ * dist x y := by gcongr
  · intro x
    have := hrep x
    rw [mem_ball] at this
    exact hδf (by first | exact this | (rw [dist_comm]; exact this))
