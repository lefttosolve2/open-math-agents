import OMAStatements.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis
import Mathlib

theorem OMA.solution :
    type_of% @OMA.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis.main := by
  intro n hn
  haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  haveI : NeZero (n : ℚ) := ⟨by exact_mod_cast Nat.pos_iff_ne_zero.mp hn⟩
  haveI hc : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  refine ⟨hζ.integralPowerBasis, ?_, ?_⟩
  · rw [IsPrimitiveRoot.integralPowerBasis_gen]
    exact hζ
  · exact IsPrimitiveRoot.integralPowerBasis_dim hζ
