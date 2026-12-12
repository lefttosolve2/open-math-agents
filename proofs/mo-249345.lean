import OMAStatements.S_mo_249345
import Mathlib

open OMA.S_mo_249345

theorem OMA.P249345.tuple (σ : Fin 6 → Fin 3) : σ = ![σ 0, σ 1, σ 2, σ 3, σ 4, σ 5] := by
  funext i
  fin_cases i <;> rfl

theorem OMA.P249345.lower : ∀ a b c d e f : Fin 3, 18 ≤ makespan ![a, b, c, d, e, f] := by
  decide +kernel

theorem OMA.P249345.sq : ∀ a b c d e f : Fin 3, 811 ≤ sumsq ![a, b, c, d, e, f] := by
  decide +kernel

theorem OMA.P249345.ties : ∀ a b c d e f : Fin 3,
    sumsq ![a, b, c, d, e, f] = 811 → makespan ![a, b, c, d, e, f] ≤ 19 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_249345.main := by
  have h2 : sumsq ![0, 1, 2, 0, 1, 2] = 811 := by decide +kernel
  refine ⟨⟨![0, 1, 1, 2, 2, 2], by decide +kernel⟩, ?_, ⟨![0, 1, 2, 0, 1, 2], ?_, by decide +kernel, ?_⟩⟩
  · intro σ
    rw [OMA.P249345.tuple σ]
    exact OMA.P249345.lower _ _ _ _ _ _
  · intro τ
    rw [h2, OMA.P249345.tuple τ]
    exact OMA.P249345.sq _ _ _ _ _ _
  · intro τ hτ
    rw [h2, OMA.P249345.tuple τ] at hτ
    rw [OMA.P249345.tuple τ]
    exact OMA.P249345.ties _ _ _ _ _ _ hτ
