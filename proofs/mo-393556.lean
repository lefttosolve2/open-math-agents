import OMAStatements.S_mo_393556
import Mathlib

/-!
‖exp z‖ = exp (re z) ≤ 1 iff re z ≤ 0, and exp never vanishes; conversely take z = log w,
whose real part is log ‖w‖ ≤ 0. Periodicity: exp (n * 2πi) = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  refine ⟨fun w => ⟨?_, ?_⟩, fun z n => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.exp_ne_zero z, ?_⟩
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.2 hz
  · rintro ⟨hw, h1⟩
    refine ⟨Complex.log w, ?_, Complex.exp_log hw⟩
    rw [Complex.log_re]
    exact Real.log_nonpos (norm_nonneg w) h1
  · rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
