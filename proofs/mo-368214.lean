import OMAStatements.S_mo_368214

namespace OMA.P_mo_368214

open OMA.S_mo_368214

theorem solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ hcomm
  have hind : ∀ n : ℕ, Q ^ (n + 1) * P - P * Q ^ (n + 1) =
      (((n + 1 : ℕ) : ℂ) * Complex.I) • Q ^ n := by
    intro n
    induction n with
    | zero =>
      simpa using hcomm
    | succ n ih =>
      calc
        Q ^ (n + 2) * P - P * Q ^ (n + 2)
          = Q * (Q ^ (n + 1) * P - P * Q ^ (n + 1)) + (Q * P - P * Q) * Q ^ (n + 1) := by
            rw [pow_succ', pow_succ']; noncomm_ring
        _ = Q * ((((n + 1 : ℕ) : ℂ) * Complex.I) • Q ^ n) +
            (Complex.I • (1 : H →L[ℂ] H)) * Q ^ (n + 1) := by
            rw [ih, hcomm]
        _ = (((n + 1 : ℕ) : ℂ) * Complex.I) • (Q * Q ^ n) + Complex.I • Q ^ (n + 1) := by
            rw [mul_smul_comm, smul_mul_assoc, one_mul]
        _ = (((n + 2 : ℕ) : ℂ) * Complex.I) • Q ^ (n + 1) := by
            rw [← pow_succ', ← add_smul]
            congr 1
            push_cast
            ring
  have hne : ∀ n : ℕ, Q ^ n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact one_ne_zero
    | succ n ih =>
      intro h0
      have h := hind n
      rw [h0, zero_mul, mul_zero, sub_self] at h
      have hc : ((n + 1 : ℕ) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) Complex.I_ne_zero
      exact ih ((smul_eq_zero.mp h.symm).resolve_left hc)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hnorm_pos : 0 < ‖Q ^ n‖ := norm_pos_iff.mpr (hne n)
  have hle : ((n + 1 : ℕ) : ℝ) * ‖Q ^ n‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖Q ^ n‖ := by
    have h1 : ‖(((n + 1 : ℕ) : ℂ) * Complex.I) • Q ^ n‖ = ((n + 1 : ℕ) : ℝ) * ‖Q ^ n‖ := by
      rw [norm_smul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
    rw [← h1, ← hind n]
    calc
      ‖Q ^ (n + 1) * P - P * Q ^ (n + 1)‖
        ≤ ‖Q ^ (n + 1) * P‖ + ‖P * Q ^ (n + 1)‖ := norm_sub_le _ _
      _ ≤ ‖Q ^ (n + 1)‖ * ‖P‖ + ‖P‖ * ‖Q ^ (n + 1)‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖Q ^ (n + 1)‖ * ‖P‖ := by ring
      _ ≤ 2 * (‖Q‖ * ‖Q ^ n‖) * ‖P‖ := by
        have hq : ‖Q ^ (n + 1)‖ ≤ ‖Q‖ * ‖Q ^ n‖ := by
          rw [pow_succ']
          exact norm_mul_le _ _
        have hp : 0 ≤ ‖P‖ := norm_nonneg P
        nlinarith
      _ = 2 * ‖Q‖ * ‖P‖ * ‖Q ^ n‖ := by ring
  have hle' : ((n + 1 : ℕ) : ℝ) ≤ 2 * ‖Q‖ * ‖P‖ := le_of_mul_le_mul_right hle hnorm_pos
  push_cast at hle'
  linarith

end OMA.P_mo_368214

theorem OMA.solution : type_of% @OMA.S_mo_368214.main :=
  OMA.P_mo_368214.solution
