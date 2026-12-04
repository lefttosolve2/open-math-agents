import OMAStatements.S_mo_368214
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  -- Step 1: commutator of Q with powers of P
  have step1 : ∀ n : ℕ, Q * P ^ (n + 1) - P ^ (n + 1) * Q
      = ((n + 1 : ℕ) : ℂ) • (Complex.I • P ^ n) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have e : Q * P ^ (n + 1 + 1) - P ^ (n + 1 + 1) * Q
          = (Q * P ^ (n + 1) - P ^ (n + 1) * Q) * P + P ^ (n + 1) * (Q * P - P * Q) := by
        rw [pow_succ P (n + 1)]
        noncomm_ring
      rw [e, ih, h, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_one, ← pow_succ,
        Nat.cast_succ (n + 1), add_smul, one_smul]
  -- Step 2: norm bound
  have step2 : ∀ n : ℕ, ((n : ℝ) + 1) * ‖P ^ n‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖P ^ n‖ := by
    intro n
    have h1 : ‖((n + 1 : ℕ) : ℂ) • (Complex.I • P ^ n)‖ = ((n : ℝ) + 1) * ‖P ^ n‖ := by
      rw [norm_smul, norm_smul, Complex.norm_natCast, Complex.norm_I, one_mul]
      push_cast
      ring
    have h2 : ‖P ^ (n + 1)‖ ≤ ‖P ^ n‖ * ‖P‖ := by
      rw [pow_succ]
      exact norm_mul_le _ _
    have h3 : ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖P ^ n‖ := by
      have a1 := norm_sub_le (Q * P ^ (n + 1)) (P ^ (n + 1) * Q)
      have a2 := norm_mul_le Q (P ^ (n + 1))
      have a3 := norm_mul_le (P ^ (n + 1)) Q
      have a4 : ‖Q‖ * ‖P ^ (n + 1)‖ ≤ ‖Q‖ * (‖P ^ n‖ * ‖P‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg Q)
      nlinarith [norm_nonneg Q, norm_nonneg P, norm_nonneg (P ^ n)]
    rw [← h1, ← step1 n]
    exact h3
  -- Step 3: some power of P vanishes
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hPN : P ^ N = 0 := by
    by_contra hne
    have hpos : 0 < ‖P ^ N‖ := norm_pos_iff.mpr hne
    have := step2 N
    nlinarith
  -- Step 4: downward induction
  have down : ∀ m : ℕ, P ^ (m + 1) = 0 → P ^ m = 0 := by
    intro m hm
    have s := step1 m
    rw [hm, mul_zero, zero_mul, sub_zero] at s
    have s' := s.symm
    rw [smul_eq_zero] at s'
    rcases s' with s' | s'
    · exact absurd s' (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    · rw [smul_eq_zero] at s'
      rcases s' with s' | s'
      · exact absurd s' Complex.I_ne_zero
      · exact s'
  have all : ∀ m : ℕ, P ^ m = 0 → False := by
    intro m
    induction m with
    | zero =>
      intro h0
      rw [pow_zero] at h0
      exact one_ne_zero h0
    | succ m ih => exact fun hm => ih (down m hm)
  exact all N hPN
