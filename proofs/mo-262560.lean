import OMAStatements.S_mo_262560
import Mathlib

-- Problem: mo-262560, two points of the unit circle are joined by a continuous path inside the circle
-- Upstream: formal-conjectures statements/mo-262560.lean:0 (declaration OMA.S_mo_262560.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: C t = exp (i (arg A + t (arg B - arg A))).

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have eA : Complex.exp (A.arg * Complex.I) = A := by
    have h := Complex.norm_mul_exp_arg_mul_I A
    rw [hA] at h
    simpa using h
  have eB : Complex.exp (B.arg * Complex.I) = B := by
    have h := Complex.norm_mul_exp_arg_mul_I B
    rw [hB] at h
    simpa using h
  refine ⟨fun t => Complex.exp (((A.arg + t * (B.arg - A.arg) : ℝ) : ℂ) * Complex.I),
    by fun_prop, ?_, ?_, fun t => Complex.norm_exp_ofReal_mul_I _⟩
  · show Complex.exp (((A.arg + (0 : ℝ) * (B.arg - A.arg) : ℝ) : ℂ) * Complex.I) = A
    rw [show A.arg + (0 : ℝ) * (B.arg - A.arg) = A.arg by ring, eA]
  · show Complex.exp (((A.arg + (1 : ℝ) * (B.arg - A.arg) : ℝ) : ℂ) * Complex.I) = B
    rw [show A.arg + (1 : ℝ) * (B.arg - A.arg) = B.arg by ring, eB]
