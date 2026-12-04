import OMAStatements.S_mo_393556
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  refine ⟨fun w => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.exp_ne_zero z, ?_⟩
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hz
  · rintro ⟨hw, hn⟩
    refine ⟨Complex.log w, ?_, Complex.exp_log hw⟩
    rw [Complex.log_re]
    exact Real.log_nonpos (norm_nonneg w) hn
  · intro z n
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
