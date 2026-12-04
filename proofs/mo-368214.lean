import OMAStatements.S_mo_368214
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  have hrec : ∀ n : ℕ, Q * P ^ (n + 1) - P ^ (n + 1) * Q = (((n : ℂ) + 1) * Complex.I) • P ^ n := by
    intro n
    induction n with
    | zero => simp [h]
    | succ k ih =>
      have e : Q * P ^ (k + 1 + 1) - P ^ (k + 1 + 1) * Q
          = (Q * P ^ (k + 1) - P ^ (k + 1) * Q) * P + P ^ (k + 1) * (Q * P - P * Q) := by
        rw [pow_succ P (k + 1)]; noncomm_ring
      rw [e, ih, h]
      rw [smul_mul_assoc, mul_smul_comm, mul_one, ← pow_succ, ← add_smul]
      congr 1
      push_cast; ring
  have hne : ∀ n : ℕ, P ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact one_ne_zero
    | succ k ih =>
      intro hk
      have := hrec k
      rw [hk, mul_zero, zero_mul, sub_zero, eq_comm, smul_eq_zero] at this
      rcases this with h1 | h1
      · have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        exact mul_ne_zero this Complex.I_ne_zero h1
      · exact ih h1
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hb := congrArg norm (hrec n)
  rw [norm_smul] at hb
  have h1 : ‖((n : ℂ) + 1) * Complex.I‖ = (n : ℝ) + 1 := by
    rw [norm_mul, Complex.norm_I, mul_one]; exact_mod_cast Complex.norm_natCast (n + 1)
  rw [h1] at hb
  have h2 : ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖P ^ n‖ := by
    calc ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤ ‖Q * P ^ (n + 1)‖ + ‖P ^ (n + 1) * Q‖ := norm_sub_le _ _
      _ ≤ ‖Q‖ * ‖P ^ (n + 1)‖ + ‖P ^ (n + 1)‖ * ‖Q‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖Q‖ * (‖P ^ n‖ * ‖P‖) + (‖P ^ n‖ * ‖P‖) * ‖Q‖ := by
        rw [pow_succ]
        gcongr <;> exact norm_mul_le _ _
      _ = 2 * ‖Q‖ * ‖P‖ * ‖P ^ n‖ := by ring
  have hpos : 0 < ‖P ^ n‖ := norm_pos_iff.mpr (hne n)
  rw [hb] at h2
  have : (n : ℝ) + 1 ≤ 2 * ‖Q‖ * ‖P‖ := le_of_mul_le_mul_right h2 hpos
  linarith
