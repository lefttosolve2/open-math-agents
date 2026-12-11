import OMAStatements.S_mse_2701922
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2701922.main := by
  intro G _ h
  refine ⟨{ carrier := {y | ∃ x : G, y = x ^ 3}
            mul_mem' := ?_
            one_mem' := ⟨1, by simp⟩
            inv_mem' := ?_ }, rfl, ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, (h a b).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, by rw [inv_pow]⟩
  · constructor
    rintro _ ⟨a, rfl⟩ g
    exact ⟨g * a * g⁻¹, by rw [conj_pow]⟩
