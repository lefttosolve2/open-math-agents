import OMAStatements.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis
import Mathlib

-- Problem: wp-characterize-all-algebraic-number-fields-that-have-some-power-basis
-- Upstream: https://en.wikipedia.org/wiki/Algebraic_number_field#Bases_for_number_fields (listed on
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis.main := by
  intro n hn
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := CyclotomicField.isCyclotomicExtension n ℚ
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  exact ⟨hζ.integralPowerBasis, by rw [IsPrimitiveRoot.integralPowerBasis_gen]; exact hζ, by simp⟩
