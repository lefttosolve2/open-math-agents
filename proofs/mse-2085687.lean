import OMAStatements.S_mse_2085687
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2085687.main := by
  intro a b
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, fun x => by simp⟩
  have hz : (⟨a, b⟩ : ℂ) ≠ 0 := by
    intro h0
    apply h
    rw [Complex.ext_iff] at h0
    simpa using h0
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
  have hr : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [← hn]
    exact norm_ne_zero_iff.mpr hz
  refine ⟨Complex.arg ⟨a, b⟩, fun x => ?_⟩
  rw [Real.cos_sub, Complex.cos_arg hz, Complex.sin_arg, hn]
  field_simp
