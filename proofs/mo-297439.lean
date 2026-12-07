import OMAStatements.S_mo_297439

-- Problem: mo-297439: the Hopf map sends C² to a point on a sphere of radius |z|²+|w|²
-- Verified locally (Lean 4.19.0 + Mathlib v4.19.0) in ExperimentEML
-- experiments/lefttosolve/LTSBatch2.lean; the LTS checker is the arbiter.

theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring
