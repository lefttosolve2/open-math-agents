import OMAStatements.S_mse_1144995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1144995.main := by
  have key : ∀ (G : Type) [CommGroup G], (∀ a b : G, a / b = b / a) ↔ ∀ a : G, a * a = 1 := by
    intro G _
    constructor
    · intro h a
      have h1 := h a 1
      rw [div_one, one_div] at h1
      calc a * a = a * a⁻¹ := by rw [← h1]
        _ = 1 := mul_inv_cancel a
    · intro h a b
      have hinv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (h x)
      rw [div_eq_mul_inv, div_eq_mul_inv, hinv, hinv, mul_comm]
  exact ⟨key, ℤˣ, inferInstance, ⟨⟨-1, 1, by decide⟩⟩, (key ℤˣ).mpr fun a => Int.units_mul_self a⟩
