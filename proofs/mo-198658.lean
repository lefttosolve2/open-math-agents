import OMAStatements.S_mo_198658
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_198658.main := by
  intro A _ _ _ a b h
  have key : ∀ n : ℕ, b * a ^ (n + 1) - a ^ (n + 1) * b = ((n : ℝ) + 1) • a ^ n := by
    intro n
    induction n with
    | zero => simp [h]
    | succ n ih =>
      have e : b * a ^ (n + 2) - a ^ (n + 2) * b
          = (b * a ^ (n + 1) - a ^ (n + 1) * b) * a + a ^ (n + 1) * (b * a - a * b) := by
        simp only [pow_succ]; noncomm_ring
      rw [e, ih, h, smul_mul_assoc, ← pow_succ, mul_one]
      push_cast
      module
  by_cases hz : ∃ n : ℕ, a ^ n = 0
  · classical
    obtain ⟨m, hm, hmin⟩ : ∃ m, a ^ m = 0 ∧ ∀ j < m, a ^ j ≠ 0 :=
      ⟨Nat.find hz, Nat.find_spec hz, fun j hj => Nat.find_min hz hj⟩
    rcases m with _ | k
    · simp at hm
    · have hk : a ^ k ≠ 0 := hmin k (by omega)
      have := key k
      rw [hm] at this
      have h0 : ((k : ℝ) + 1) • a ^ k = 0 := by rw [← this]; simp
      rcases smul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 (by positivity)
      · exact hk h1
  · push Not at hz
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
    have hpos : 0 < ‖a ^ n‖ := norm_pos_iff.mpr (hz n)
    have h1 := congrArg norm (key n)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    have h2 : ‖b * a ^ (n + 1) - a ^ (n + 1) * b‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖a ^ n‖ := by
      have e1 : ‖a ^ (n + 1)‖ ≤ ‖a ^ n‖ * ‖a‖ := by
        rw [pow_succ]; exact norm_mul_le _ _
      calc ‖b * a ^ (n + 1) - a ^ (n + 1) * b‖
          ≤ ‖b * a ^ (n + 1)‖ + ‖a ^ (n + 1) * b‖ := norm_sub_le _ _
        _ ≤ ‖b‖ * ‖a ^ (n + 1)‖ + ‖a ^ (n + 1)‖ * ‖b‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖b‖ * (‖a ^ n‖ * ‖a‖) + (‖a ^ n‖ * ‖a‖) * ‖b‖ := by
            gcongr
        _ = 2 * ‖a‖ * ‖b‖ * ‖a ^ n‖ := by ring
    rw [h1] at h2
    have : (n : ℝ) + 1 ≤ 2 * ‖a‖ * ‖b‖ := le_of_mul_le_mul_right (by linarith) hpos
    linarith