import OMAStatements.S_mse_1136168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1136168.main := by
  intro G _ H a b
  constructor
  · intro h
    have ha : a ∈ (fun x => x * b) '' (H : Set G) := by
      rw [← h]
      exact ⟨1, H.one_mem, one_mul a⟩
    obtain ⟨x, hx, hxa⟩ := ha
    have e : a * b⁻¹ = x := by
      rw [← hxa]
      simp
    rw [e]
    exact hx
  · intro h
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x * (a * b⁻¹), H.mul_mem hx h, by simp [mul_assoc]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x * (a * b⁻¹)⁻¹, H.mul_mem hx (H.inv_mem h), by simp [mul_assoc]⟩
