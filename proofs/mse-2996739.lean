import OMAStatements.S_mse_2996739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2996739.main := by
  intro G _ a b H K hab
  have key : ∀ (a b : G) (H K : Subgroup G),
      (fun x => a * x) '' (H : Set G) = (fun x => b * x) '' (K : Set G) → H ≤ K := by
    intro a b H K hab h hh
    have m1 : a * h ∈ (fun x => b * x) '' (K : Set G) := by
      rw [← hab]
      exact ⟨h, hh, rfl⟩
    have m0 : a * 1 ∈ (fun x => b * x) '' (K : Set G) := by
      rw [← hab]
      exact ⟨1, H.one_mem, rfl⟩
    obtain ⟨k1, hk1, e1⟩ := m1
    obtain ⟨k0, hk0, e0⟩ := m0
    have e1' : b * k1 = a * h := e1
    have e0' : b * k0 = a * 1 := e0
    rw [mul_one] at e0'
    have e2 : b * k1 = b * k0 * h := by
      rw [e0']
      exact e1'
    have e3 : k1 = k0 * h := by
      rw [mul_assoc] at e2
      exact mul_left_cancel e2
    have e4 : h = k0⁻¹ * k1 := by
      rw [e3, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [e4]
    exact K.mul_mem (K.inv_mem hk0) hk1
  exact le_antisymm (key a b H K hab) (key b a K H hab.symm)
