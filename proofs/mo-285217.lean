import OMAStatements.S_mo_285217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285217.main := by
  intro n d hn X y ℓ p lam L _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun β => ?_, fun β γ => ?_⟩
  · rw [← Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hn'.ne']
  · constructor
    · intro h
      have := div_le_div_of_nonneg_right h hn'.le
      rwa [add_div, add_div, mul_div_cancel_left₀ _ hn'.ne', mul_div_cancel_left₀ _ hn'.ne'] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h hn'.le
      rwa [mul_add, mul_add, mul_div_cancel₀ _ hn'.ne', mul_div_cancel₀ _ hn'.ne'] at this
