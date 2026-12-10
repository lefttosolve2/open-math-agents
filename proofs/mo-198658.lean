import OMAStatements.S_mo_198658

namespace OMA.P198658

/-- Wielandt's identity: `b aⁿ⁺¹ - aⁿ⁺¹ b = (n+1) aⁿ` whenever `b a - a b = 1`. -/
lemma comm_pow {A : Type} [Ring A] (a b : A) (h : b * a - a * b = 1) :
    ∀ n : ℕ, b * a ^ (n + 1) - a ^ (n + 1) * b = ((n : A) + 1) * a ^ n := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hb : b * a = a * b + 1 := by rw [← h]; abel
    have hcomm : (n : A) * a = a * n := (Nat.cast_commute n a).eq
    calc b * a ^ (n + 1 + 1) - a ^ (n + 1 + 1) * b
        = (b * a ^ (n + 1) - a ^ (n + 1) * b) * a + a ^ (n + 1) * (b * a - a * b) := by
          rw [pow_succ a (n + 1)]; noncomm_ring
      _ = (((n + 1 : ℕ) : A) + 1) * a ^ (n + 1) := by
          rw [ih, h, pow_succ a n]; push_cast; noncomm_ring

end OMA.P198658

open OMA.P198658 in
theorem OMA.solution : type_of% @OMA.S_mo_198658.main := by
  intro A _ _ _ a b h
  -- no power of `a` vanishes
  have hne : ∀ n : ℕ, a ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hz
      have e := comm_pow a b h n
      rw [hz, mul_zero, zero_mul, sub_zero] at e
      have : ((n : ℝ) + 1) • a ^ n = 0 := by
        rw [Algebra.smul_def]; push_cast; simpa using e.symm
      rcases smul_eq_zero.mp this with h1 | h1
      · have : (0 : ℝ) < n + 1 := by positivity
        linarith
      · exact ih h1
  -- (n+1) ‖aⁿ‖ ≤ 2 ‖a‖ ‖b‖ ‖aⁿ‖ for every n
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
  have e := comm_pow a b h n
  have hpos : 0 < ‖a ^ n‖ := norm_pos_iff.mpr (hne n)
  have key : ((n : ℝ) + 1) * ‖a ^ n‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖a ^ n‖ := by
    have lhs : ‖((n : A) + 1) * a ^ n‖ = ((n : ℝ) + 1) * ‖a ^ n‖ := by
      have : ((n : A) + 1) * a ^ n = ((n : ℝ) + 1) • a ^ n := by
        rw [Algebra.smul_def]; push_cast; rfl
      rw [this, norm_smul]
      congr 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp : ‖a ^ (n + 1)‖ ≤ ‖a ^ n‖ * ‖a‖ := by
      rw [pow_succ]; exact norm_mul_le _ _
    calc ((n : ℝ) + 1) * ‖a ^ n‖ = ‖b * a ^ (n + 1) - a ^ (n + 1) * b‖ := by rw [e, lhs]
      _ ≤ ‖b * a ^ (n + 1)‖ + ‖a ^ (n + 1) * b‖ := norm_sub_le _ _
      _ ≤ ‖b‖ * ‖a ^ (n + 1)‖ + ‖a ^ (n + 1)‖ * ‖b‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖b‖ * (‖a ^ n‖ * ‖a‖) + (‖a ^ n‖ * ‖a‖) * ‖b‖ := by
          gcongr
      _ = 2 * ‖a‖ * ‖b‖ * ‖a ^ n‖ := by ring
  have := le_of_mul_le_mul_right key hpos
  linarith
