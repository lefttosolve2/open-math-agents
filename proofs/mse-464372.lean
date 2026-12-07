import OMAStatements.S_mse_464372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_464372.main := by
  intro n x y hx _ h
  have hxx : x ⬝ᵥ x ≠ 0 := fun h0 => hx (dotProduct_self_eq_zero.mp h0)
  have hz : (y - ((y ⬝ᵥ x) / (x ⬝ᵥ x)) • x) ⬝ᵥ x = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hxx, sub_self]
  have hzy := h _ hz
  have hzz : (y - ((y ⬝ᵥ x) / (x ⬝ᵥ x)) • x) ⬝ᵥ (y - ((y ⬝ᵥ x) / (x ⬝ᵥ x)) • x) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hzy, hz, mul_zero, sub_zero]
  exact ⟨(y ⬝ᵥ x) / (x ⬝ᵥ x), sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzz)⟩
