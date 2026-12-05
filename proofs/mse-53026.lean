import OMAStatements.S_mse_53026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_53026.main := by
  intro G _ _
  have h : ∏ x : G, x⁻¹ = ∏ x : G, x := Fintype.prod_equiv (Equiv.inv G) _ _ (fun x => rfl)
  rw [Finset.prod_inv_distrib] at h
  rw [sq]
  calc (∏ x : G, x) * (∏ x : G, x) = (∏ x : G, x) * (∏ x : G, x)⁻¹ := by rw [h]
    _ = 1 := by simp
