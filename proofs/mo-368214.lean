import OMAStatements.S_mo_368214

/-- Proof of the Wielandt–Wintner theorem: bounded operators on a nonzero complex Hilbert space
cannot satisfy `[Q, P] = i • 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ hcomm
  have hcomm_pow : ∀ n : ℕ, Q ^ (n + 1) * P - P * Q ^ (n + 1) =
      (((n + 1 : ℕ) : ℂ) * Complex.I) • Q ^ n := by
    intro n
    induction n with
    | zero => simpa using hcomm
    | succ k ih =>
      have hsplit : Q ^ (k + 2) * P - P * Q ^ (k + 2) =
          Q * (Q ^ (k + 1) * P - P * Q ^ (k + 1)) + (Q * P - P * Q) * Q ^ (k + 1) := by
        calc
          Q ^ (k + 2) * P - P * Q ^ (k + 2)
            = Q * Q ^ (k + 1) * P - P * (Q * Q ^ (k + 1)) := by
                rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ']
          _ = Q * (Q ^ (k + 1) * P - P * Q ^ (k + 1)) + (Q * P - P * Q) * Q ^ (k + 1) := by
                noncomm_ring
      rw [hsplit, ih, hcomm]
      rw [mul_smul_comm, ← pow_succ', smul_mul_assoc, one_mul, ← add_smul]
      congr 1
      push_cast
      ring
  have hne : ∀ n : ℕ, Q ^ n ≠ 0 := by
    by_contra hzero
    push Not at hzero
    classical
    let m := Nat.find hzero
    have hm_spec : Q ^ m = 0 := Nat.find_spec hzero
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm_spec
      exact one_ne_zero hm_spec
    let k := m - 1
    have hk_succ : k + 1 = m := Nat.sub_add_cancel hm_pos
    have hk_ne : Q ^ k ≠ 0 := Nat.find_min hzero (by omega)
    have hid := hcomm_pow k
    rw [hk_succ, hm_spec, zero_mul, mul_zero, sub_self] at hid
    have hcoeff : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne') Complex.I_ne_zero
    exact hk_ne (smul_eq_zero.mp hid.symm |>.resolve_left hcoeff)
  obtain ⟨N, hN⟩ := exists_nat_gt (‖Q * P‖ + ‖P * Q‖)
  have hid := congrArg norm (hcomm_pow N)
  have hLHS_le : ‖Q ^ (N + 1) * P - P * Q ^ (N + 1)‖ ≤ (‖Q * P‖ + ‖P * Q‖) * ‖Q ^ N‖ := by
    have h1 : Q ^ (N + 1) * P = Q ^ N * (Q * P) := by
      rw [pow_succ, mul_assoc]
    have h2 : P * Q ^ (N + 1) = (P * Q) * Q ^ N := by
      rw [pow_succ', ← mul_assoc]
    calc
      ‖Q ^ (N + 1) * P - P * Q ^ (N + 1)‖
        ≤ ‖Q ^ (N + 1) * P‖ + ‖P * Q ^ (N + 1)‖ := norm_sub_le _ _
      _ = ‖Q ^ N * (Q * P)‖ + ‖(P * Q) * Q ^ N‖ := by rw [h1, h2]
      _ ≤ ‖Q ^ N‖ * ‖Q * P‖ + ‖P * Q‖ * ‖Q ^ N‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (‖Q * P‖ + ‖P * Q‖) * ‖Q ^ N‖ := by ring
  have hRHS_eq : ‖(((N + 1 : ℕ) : ℂ) * Complex.I) • Q ^ N‖ = ((N + 1 : ℕ) : ℝ) * ‖Q ^ N‖ := by
    rw [norm_smul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
  rw [hRHS_eq] at hid
  have hnorm_pos : 0 < ‖Q ^ N‖ := norm_pos_iff.mpr (hne N)
  have hle : ((N + 1 : ℕ) : ℝ) ≤ ‖Q * P‖ + ‖P * Q‖ := by
    have hmul_le : ((N + 1 : ℕ) : ℝ) * ‖Q ^ N‖ ≤ (‖Q * P‖ + ‖P * Q‖) * ‖Q ^ N‖ := by
      linarith [hid, hLHS_le]
    exact le_of_mul_le_mul_right hmul_le hnorm_pos
  have hN1 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  linarith
