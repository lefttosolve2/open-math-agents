import OMAStatements.S_mse_3573254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3573254.main := by
  intro T hT hp
  have h := hp 0
  simp only [zero_add, mul_zero, Real.cos_zero] at h
  have c1 := Real.cos_le_one T
  have c2 := Real.cos_le_one (Real.sqrt 3 / 2 * T)
  have e1 : Real.cos T = 1 := by linarith
  have e2 : Real.cos (Real.sqrt 3 / 2 * T) = 1 := by linarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff T).mp e1
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp e2
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm
    exact hT hm.symm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← hm] at hk
  have hs : Real.sqrt 3 = ((2 * k / m : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hm0]
    apply mul_right_cancel₀ hpi
    linarith
  have h3 : Irrational (Real.sqrt 3) := by
    have := Nat.prime_three.irrational_sqrt
    simpa using this
  exact h3 ⟨_, hs.symm⟩
