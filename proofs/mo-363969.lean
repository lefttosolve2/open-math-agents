import OMAStatements.S_mo_363969
import Mathlib

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_363969.main := by
  intro adjacent Word cyc prime trail
  have hp : prime ⟨8, ![0, 1, 2, 0, 1, 2, 0, 3, 4]⟩ := by
    simp only [prime, cyc, adjacent]
    decide +kernel
  have hnt : ¬ trail ⟨8, ![0, 1, 2, 0, 1, 2, 0, 3, 4]⟩ := by
    simp only [trail]
    intro h
    have := @h 0 3 (by decide +kernel)
    exact absurd this (by decide)
  refine ⟨⟨8, ![0, 1, 2, 0, 1, 2, 0, 3, 4]⟩, hp, hnt, ?_⟩
  intro S hS z hz0 hz1
  have hpS : (⟨8, ![0, 1, 2, 0, 1, 2, 0, 3, 4]⟩ : Word) ∉ S := fun h => hnt (hS _ h).2
  rw [Finset.prod_insert hpS]
  have hpos : 0 < ∏ w ∈ S, (1 - z ^ (w.1 + 1))⁻¹ := by
    apply Finset.prod_pos
    intro w _
    have : z ^ (w.1 + 1) < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
    have : 0 < 1 - z ^ (w.1 + 1) := by linarith
    positivity
  have h9 : 0 < z ^ (8 + 1) := by positivity
  have h9' : z ^ (8 + 1) < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
  have hgt : 1 < (1 - z ^ (8 + 1))⁻¹ := by
    rw [lt_inv_comm₀ one_pos (by linarith), inv_one]; linarith
  show _ < (1 - z ^ (8 + 1))⁻¹ * _
  nlinarith
