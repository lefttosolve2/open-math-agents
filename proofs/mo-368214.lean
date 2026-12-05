import OMAStatements.S_mo_368214
import Mathlib

namespace OMA.S_mo_368214

private lemma comm_pow {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q P : H →L[ℂ] H) (hQP : Q * P - P * Q = Complex.I • 1) :
    ∀ n : ℕ, Q ^ (n + 1) * P - P * Q ^ (n + 1) = (((n + 1 : ℕ) : ℂ) * Complex.I) • Q ^ n := by
  intro n
  induction n with
  | zero =>
    simpa using hQP
  | succ n ih =>
    have hsplit : Q ^ (n + 2) * P - P * Q ^ (n + 2) =
        Q * (Q ^ (n + 1) * P - P * Q ^ (n + 1)) + (Q * P - P * Q) * Q ^ (n + 1) := by
      have h1 : Q ^ (n + 2) = Q * Q ^ (n + 1) := pow_succ' Q (n + 1)
      have h2 : Q ^ (n + 2) = Q ^ (n + 1) * Q := pow_succ Q (n + 1)
      calc
        Q ^ (n + 2) * P - P * Q ^ (n + 2)
            = Q * (Q ^ (n + 1) * P) - P * (Q * Q ^ (n + 1)) := by rw [h1, mul_assoc]
        _ = Q * (Q ^ (n + 1) * P - P * Q ^ (n + 1)) + (Q * P - P * Q) * Q ^ (n + 1) := by
              noncomm_ring
    rw [hsplit, ih, hQP]
    simp only [mul_smul_comm, smul_mul_assoc, one_mul, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

private theorem w_main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (Q P : H →L[ℂ] H), IsSelfAdjoint Q → IsSelfAdjoint P → Q * P - P * Q ≠ Complex.I • 1 := by
  intro H _ _ _ _ Q P _ _ hQP
  have hQpow_ne : ∀ n : ℕ, Q ^ n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      simpa using (one_ne_zero : (1 : H →L[ℂ] H) ≠ 0)
    | succ n ih =>
      intro h0
      have hc := comm_pow Q P hQP n
      rw [h0, zero_mul, mul_zero, sub_self] at hc
      have hcoeff : (((n + 1 : ℕ) : ℂ) * Complex.I) ≠ 0 := by
        exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)) Complex.I_ne_zero
      have hQn0 : Q ^ n = 0 := (smul_eq_zero.1 hc.symm).resolve_left hcoeff
      exact ih hQn0
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hc := comm_pow Q P hQP n
  have hnorm_lhs : ‖Q ^ (n + 1) * P - P * Q ^ (n + 1)‖ = ((n + 1 : ℕ) : ℝ) * ‖Q ^ n‖ := by
    rw [hc, norm_smul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
  have hnorm_rhs : ‖Q ^ (n + 1) * P - P * Q ^ (n + 1)‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖Q ^ n‖ := by
    have h1 : ‖Q ^ (n + 1) * P‖ ≤ ‖Q‖ * ‖Q ^ n‖ * ‖P‖ := by
      calc
        ‖Q ^ (n + 1) * P‖ ≤ ‖Q ^ (n + 1)‖ * ‖P‖ := norm_mul_le _ _
        _ = ‖Q * Q ^ n‖ * ‖P‖ := by rw [pow_succ']
        _ ≤ (‖Q‖ * ‖Q ^ n‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    have h2 : ‖P * Q ^ (n + 1)‖ ≤ ‖P‖ * (‖Q‖ * ‖Q ^ n‖) := by
      calc
        ‖P * Q ^ (n + 1)‖ ≤ ‖P‖ * ‖Q ^ (n + 1)‖ := norm_mul_le _ _
        _ = ‖P‖ * ‖Q * Q ^ n‖ := by rw [pow_succ']
        _ ≤ ‖P‖ * (‖Q‖ * ‖Q ^ n‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    have hsub := norm_sub_le (Q ^ (n + 1) * P) (P * Q ^ (n + 1))
    linarith
  have hQn_pos : 0 < ‖Q ^ n‖ := norm_pos_iff.2 (hQpow_ne n)
  have hle : ((n + 1 : ℕ) : ℝ) * ‖Q ^ n‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖Q ^ n‖ := by linarith
  have hle' : ((n + 1 : ℕ) : ℝ) ≤ 2 * ‖Q‖ * ‖P‖ := le_of_mul_le_mul_right hle hQn_pos
  push_cast at hle'
  linarith

end OMA.S_mo_368214

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := OMA.S_mo_368214.w_main
