import OMAStatements.S_mo_368214
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h1 : (1 : H →L[ℂ] H) ≠ 0 := by
    intro h0
    apply hv
    simpa using congrArg (fun T : H →L[ℂ] H => T v) h0
  have key : ∀ n : ℕ, Q * P ^ (n + 1) - P ^ (n + 1) * Q =
      (((n : ℂ) + 1) * Complex.I) • P ^ n := by
    intro n
    induction n with
    | zero => simp [h]
    | succ n ih =>
      have e : Q * P ^ (n + 1 + 1) - P ^ (n + 1 + 1) * Q =
          (Q * P ^ (n + 1) - P ^ (n + 1) * Q) * P + P ^ (n + 1) * (Q * P - P * Q) := by
        rw [pow_succ P (n + 1)]
        noncomm_ring
      rw [e, ih, h, smul_mul_assoc, mul_smul_comm, mul_one, ← pow_succ, ← add_smul]
      congr 1
      push_cast
      ring
  have hne : ∀ n : ℕ, P ^ n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact h1
    | succ n ih =>
      intro hz
      apply ih
      have e := key n
      rw [hz, mul_zero, zero_mul, sub_zero] at e
      have hc : ((n : ℂ) + 1) * Complex.I ≠ 0 :=
        mul_ne_zero (by exact_mod_cast n.succ_ne_zero) Complex.I_ne_zero
      rw [← inv_smul_smul₀ hc (P ^ n), ← e, smul_zero]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hpos : 0 < ‖P ^ n‖ := norm_pos_iff.2 (hne n)
  have e := congrArg norm (key n)
  rw [norm_smul] at e
  have hcn : ‖((n : ℂ) + 1) * Complex.I‖ = (n : ℝ) + 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast]
    push_cast
    ring
  have b1 : ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖P ^ n‖ := by
    have hp : ‖P ^ (n + 1)‖ ≤ ‖P ^ n‖ * ‖P‖ := by
      rw [pow_succ]
      exact norm_mul_le _ _
    calc ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤ ‖Q * P ^ (n + 1)‖ + ‖P ^ (n + 1) * Q‖ :=
          norm_sub_le _ _
      _ ≤ ‖Q‖ * ‖P ^ (n + 1)‖ + ‖P ^ (n + 1)‖ * ‖Q‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 2 * ‖Q‖ * ‖P‖ * ‖P ^ n‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg Q)]
  rw [e, hcn] at b1
  have h3 : ((n : ℝ) + 1) ≤ 2 * ‖Q‖ * ‖P‖ := le_of_mul_le_mul_right b1 hpos
  linarith
