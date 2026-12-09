import OMAStatements.S_mse_40996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_40996.main := by
  intro G _ hi a b
  obtain ⟨i, h⟩ := hi
  have key : ∀ j : ℕ, (∀ a b : G, (a * b) ^ j = a ^ j * b ^ j) →
      (∀ a b : G, (a * b) ^ (j + 1) = a ^ (j + 1) * b ^ (j + 1)) → b ^ j * a = a * b ^ j := by
    intro j h1 h2
    have e := h2 a b
    rw [pow_succ (a * b) j, h1 a b, pow_succ a j, pow_succ b j] at e
    calc b ^ j * a = (a ^ j)⁻¹ * (a ^ j * b ^ j * (a * b)) * b⁻¹ := by group
      _ = (a ^ j)⁻¹ * (a ^ j * a * (b ^ j * b)) * b⁻¹ := by rw [e]
      _ = a * b ^ j := by group
  have k1 := key i (fun a b => (h a b).1) (fun a b => (h a b).2.1)
  have k2 := key (i + 1) (fun a b => (h a b).2.1) (fun a b => (h a b).2.2)
  calc a * b = a * b ^ (i + 1) * (b ^ i)⁻¹ := by group
    _ = b ^ (i + 1) * a * (b ^ i)⁻¹ := by rw [k2]
    _ = b * (b ^ i * a) * (b ^ i)⁻¹ := by group
    _ = b * (a * b ^ i) * (b ^ i)⁻¹ := by rw [k1]
    _ = b * a := by group
