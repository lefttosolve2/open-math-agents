import OMAStatements.S_mo_393556
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  constructor
  · intro w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.exp_ne_zero z, ?_⟩
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hz
    · rintro ⟨hw0, hw1⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log hw0⟩
      rw [Complex.log_re]
      exact Real.log_nonpos (norm_nonneg w) hw1
  · intro z n
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
