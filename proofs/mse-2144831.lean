import OMAStatements.S_mse_2144831
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2144831.main := by
  intro G _ H x
  constructor
  · intro h
    have h1 : x * 1 ∈ (fun h => x * h) '' (H : Set G) := ⟨1, H.one_mem, rfl⟩
    rw [h] at h1
    simpa using h1
  · intro hx
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact H.mul_mem hx hh
    · intro hy
      exact ⟨x⁻¹ * y, H.mul_mem (H.inv_mem hx) hy, by simp⟩
