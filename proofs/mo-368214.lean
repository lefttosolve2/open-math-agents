import OMAStatements.S_mo_368214
import Mathlib

namespace MO368214

theorem wielandt {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (h1 : (1 : A) ≠ 0) (Q P : A)
    (h : Q * P - P * Q = Complex.I • (1 : A)) : False := by
  have hcomm : ∀ n : ℕ, Q * P ^ (n + 1) - P ^ (n + 1) * Q
      = ((n + 1 : ℕ) : ℂ) • (Complex.I • P ^ n) := by
    intro n
    induction n with
    | zero => simp [h]
    | succ n ih =>
      have hsplit : Q * P ^ (n + 1 + 1) - P ^ (n + 1 + 1) * Q
          = (Q * P ^ (n + 1) - P ^ (n + 1) * Q) * P + P ^ (n + 1) * (Q * P - P * Q) := by
        rw [pow_succ P (n + 1)]
        noncomm_ring
      rw [hsplit, ih, h, Nat.cast_succ (n + 1), add_smul, one_smul, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, mul_one, ← pow_succ]
  have hne : ∀ n : ℕ, P ^ n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact h1
    | succ n ih =>
      intro h0
      have h2 := hcomm n
      rw [h0, mul_zero, zero_mul, sub_zero] at h2
      have h3 := h2.symm
      rw [smul_eq_zero, smul_eq_zero] at h3
      rcases h3 with h3 | h3 | h3
      · exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h3
      · exact Complex.I_ne_zero h3
      · exact ih h3
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hpos : 0 < ‖P ^ n‖ := norm_pos_iff.mpr (hne n)
  have h4 : ((n : ℝ) + 1) * ‖P ^ n‖ = ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ := by
    rw [hcomm n, norm_smul, norm_smul, Complex.norm_natCast, Complex.norm_I, one_mul]
    push_cast
    ring
  have h5 : ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖P ^ n‖ := by
    have h6 : ‖P ^ (n + 1)‖ ≤ ‖P ^ n‖ * ‖P‖ := by
      rw [pow_succ]
      exact norm_mul_le _ _
    have h7 : ‖Q * P ^ (n + 1)‖ ≤ ‖Q‖ * (‖P ^ n‖ * ‖P‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h6 (norm_nonneg _))
    have h8 : ‖P ^ (n + 1) * Q‖ ≤ (‖P ^ n‖ * ‖P‖) * ‖Q‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
    have h9 := norm_sub_le (Q * P ^ (n + 1)) (P ^ (n + 1) * Q)
    nlinarith
  have h10 : ((n : ℝ) + 1) * ‖P ^ n‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖P ^ n‖ := h4.le.trans h5
  have h11 : (n : ℝ) + 1 ≤ 2 * ‖Q‖ * ‖P‖ := le_of_mul_le_mul_right h10 hpos
  linarith

end MO368214

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  refine MO368214.wielandt ?_ Q P h
  intro h1
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h2 := congrArg (fun f : H →L[ℂ] H => f x) h1
  exact hx h2
