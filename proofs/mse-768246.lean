import OMAStatements.S_mse_768246
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_768246.main := by
  intro G _ _
  have h : ∏ x : G, x⁻¹ = ∏ x : G, x := Fintype.prod_equiv (Equiv.inv G) (fun x : G => x⁻¹) (fun x : G => x)
    (fun x => rfl)
  rw [sq]
  nth_rewrite 1 [← h]
  rw [← Finset.prod_mul_distrib]
  simp
