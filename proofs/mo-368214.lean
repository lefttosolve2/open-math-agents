import OMAStatements.S_mo_368214

-- Problem: bounded operators cannot satisfy [Q, P] = iI (MathOverflow 368214)
-- Upstream: formal-conjectures statements/mo-368214.lean (declaration OMA.S_mo_368214.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Wielandt's argument: with a = Q, b = -i P we get ab - ba = 1, hence
-- a^(n+1) b - b a^(n+1) = (n+1) a^n, so a^n ≠ 0 for all n and
-- (n+1) ‖a^n‖ ≤ 2 ‖a‖ ‖b‖ ‖a^n‖, which fails for large n.

namespace OMA.P368214

theorem wielandt {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A] (a b : A)
    (h : a * b - b * a = 1) : False := by
  have key : ∀ n : ℕ, a ^ (n + 1) * b - b * a ^ (n + 1) = (n + 1) • a ^ n := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have e : a ^ (n + 1 + 1) * b - b * a ^ (n + 1 + 1) =
          a * (a ^ (n + 1) * b - b * a ^ (n + 1)) + (a * b - b * a) * a ^ (n + 1) := by
        rw [pow_succ' a (n + 1)]; noncomm_ring
      rw [e, ih, h, one_mul, mul_smul_comm, ← pow_succ', succ_nsmul _ (n + 1)]
  have hne : ∀ n : ℕ, a ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have := key n
      rw [h0, zero_mul, mul_zero, sub_zero, eq_comm] at this
      have h2 : ((n + 1 : ℕ) : ℂ) • a ^ n = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact this
      rcases smul_eq_zero.1 h2 with h3 | h3
      · have : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
        exact this h3
      · exact ih h3
  have bound : ∀ n : ℕ, ((n : ℝ) + 1) ≤ 2 * ‖a‖ * ‖b‖ := by
    intro n
    have hpos : 0 < ‖a ^ n‖ := norm_pos_iff.2 (hne n)
    have h1 : ‖(n + 1) • a ^ n‖ = ((n : ℝ) + 1) * ‖a ^ n‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast]; push_cast; ring
    have h2 : ‖a ^ (n + 1)‖ ≤ ‖a‖ * ‖a ^ n‖ := by
      rw [pow_succ']; exact norm_mul_le _ _
    have h3 : ‖a ^ (n + 1) * b - b * a ^ (n + 1)‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖a ^ n‖ := by
      calc ‖a ^ (n + 1) * b - b * a ^ (n + 1)‖
          ≤ ‖a ^ (n + 1) * b‖ + ‖b * a ^ (n + 1)‖ := norm_sub_le _ _
        _ ≤ ‖a ^ (n + 1)‖ * ‖b‖ + ‖b‖ * ‖a ^ (n + 1)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖a‖ * ‖a ^ n‖ * ‖b‖ + ‖b‖ * (‖a‖ * ‖a ^ n‖) := by
          gcongr
        _ = 2 * ‖a‖ * ‖b‖ * ‖a ^ n‖ := by ring
    rw [key n, h1] at h3
    exact le_of_mul_le_mul_right h3 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
  have := bound n
  linarith

end OMA.P368214

open OMA.P368214 in
theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  apply wielandt Q ((-Complex.I) • P)
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h, smul_smul]
  simp
