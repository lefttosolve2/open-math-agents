import OMAStatements.S_mo_478518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_478518.main := by
  refine ⟨fun q hq lam hlam => ?_, fun n => ?_⟩
  · intro a c
    have hp := Real.log_pos hq
    have hL : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hP := Complex.two_pi_I_ne_zero
    have hf (s : ℂ) : 1 - lam * Complex.exp (-(Real.log q : ℂ) * s) = 0 ↔ ∃ k : ℤ, c * (s - a) = k := by
      rw [sub_eq_zero, ← Complex.exp_log hlam, ← Complex.exp_add, eq_comm, Complex.exp_eq_one_iff]
      refine ⟨fun ⟨n, h⟩ => ⟨-n, ?_⟩, fun ⟨n, h⟩ => ⟨-n, ?_⟩⟩ <;> simp only [a, c] at * <;> field_simp at * <;> push_cast <;>
        linear_combination -h
    have hc : c ≠ 0 := div_ne_zero hL hP
    refine ⟨hf, fun d hd h => ?_⟩
    obtain ⟨k, hk⟩ := (hf (a + d)).1 ((h _).2 ⟨1, by simp⟩)
    obtain ⟨j, hj⟩ := (h (a + c⁻¹)).1 ((hf _).2 ⟨1, by simp [hc]⟩)
    simp only [add_sub_cancel_left] at hk
    have := add_left_cancel hj
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 (show j * k = 1 by
      exact_mod_cast (show (j : ℂ) * k = 1 by rw [← hk, mul_left_comm, ← this, mul_inv_cancel₀ hc])) with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact (eq_inv_of_mul_eq_one_left (by simpa using hk)).symm
    · have := eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 (show c * (d + c⁻¹) = 0 by rw [mul_add, mul_inv_cancel₀ hc]; simp [hk])).resolve_left hc)
      simp [this, c, inv_div, Complex.div_ofReal_im] at hd
      linarith [div_pos (by positivity : 0 < 2 * Real.pi) hp]
  · rcases n with _ | n
    · simp
    rw [Polynomial.derivative_X_pow, Polynomial.smul_eq_C_mul, Nat.add_sub_cancel, pow_succ]
    ring
