import OMAStatements.S_mo_352596

-- Problem: mo-352596: the trigonometric identity holds for all x iff ab = 0 (the difference of the two sides is -ab·sin³x)
-- Verified locally (Lean 4.19.0 + Mathlib v4.19.0) in ExperimentEML
-- experiments/lefttosolve/LTSBatch2.lean; the LTS checker is the arbiter.

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have h1 := h (Real.pi / 2)
    have e : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [e, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi] at h1
    have : a * b = 0 := by linarith
    exact mul_eq_zero.mp this
  · rintro (rfl | rfl) x <;> ring
