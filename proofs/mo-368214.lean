import OMAStatements.S_mo_368214
import Mathlib
open OMA.S_mo_368214
namespace OMAAux_S_mo_368214

theorem main_aux :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (Q P : H →L[ℂ] H), IsSelfAdjoint Q → IsSelfAdjoint P → Q * P - P * Q ≠ Complex.I • 1  := by
  intro H _ _ _ _ Q P _ _ h
  have hcomm : ∀ n : ℕ, Q ^ (n + 1) * P - P * Q ^ (n + 1) = (((n : ℂ) + 1) * Complex.I) • Q ^ n := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have e : Q ^ (n + 1 + 1) * P - P * Q ^ (n + 1 + 1)
          = Q * (Q ^ (n + 1) * P - P * Q ^ (n + 1)) + (Q * P - P * Q) * Q ^ (n + 1) := by
        rw [pow_succ' Q (n + 1)]
        noncomm_ring
      rw [e, ih, h, mul_smul_comm, smul_mul_assoc, one_mul, ← pow_succ', ← add_smul]
      congr 1
      push_cast
      ring
  have hne : ∀ n : ℕ, Q ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using (one_ne_zero : (1 : H →L[ℂ] H) ≠ 0)
    | succ n ih =>
      intro h0
      have := hcomm n
      rw [h0, zero_mul, mul_zero, sub_zero] at this
      have hc : (((n : ℂ) + 1) * Complex.I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast n.succ_ne_zero) Complex.I_ne_zero
      exact ih ((smul_eq_zero.1 this.symm).resolve_left hc)
  have hbound : ∀ n : ℕ, (n : ℝ) + 1 ≤ 2 * ‖Q‖ * ‖P‖ := by
    intro n
    have hpos : 0 < ‖Q ^ n‖ := norm_pos_iff.2 (hne n)
    have h1 : ‖(((n : ℂ) + 1) * Complex.I) • Q ^ n‖ = ((n : ℝ) + 1) * ‖Q ^ n‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
      congr 1
      exact_mod_cast Complex.norm_natCast (n + 1)
    have h2 : ‖Q ^ (n + 1) * P - P * Q ^ (n + 1)‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖Q ^ n‖ := by
      have a1 : ‖Q ^ (n + 1)‖ ≤ ‖Q‖ * ‖Q ^ n‖ := by
        rw [pow_succ']
        exact norm_mul_le _ _
      have a2 : ‖Q ^ (n + 1) * P‖ ≤ (‖Q‖ * ‖Q ^ n‖) * ‖P‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right a1 (norm_nonneg _))
      have a3 : ‖P * Q ^ (n + 1)‖ ≤ ‖P‖ * (‖Q‖ * ‖Q ^ n‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left a1 (norm_nonneg _))
      have a4 := norm_sub_le (Q ^ (n + 1) * P) (P * Q ^ (n + 1))
      linarith
    rw [hcomm, h1] at h2
    exact le_of_mul_le_mul_right h2 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have := hbound n
  linarith
end OMAAux_S_mo_368214

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by exact @OMAAux_S_mo_368214.main_aux
