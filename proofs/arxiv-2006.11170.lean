import OMAStatements.S_arxiv_2006_11170
import Mathlib

/-!
# Centered Gaussian exponential moment bound (arXiv:2006.11170)

Factors `exp (η * (x - μ)) = exp (-(η * μ)) * exp (η * x)` and evaluates the
unit-variance Gaussian moment generating function via `ProbabilityTheory.mgf_id_gaussianReal`.
-/

open ProbabilityTheory MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro _ _ μ η _
  have hfact : (fun x : ℝ => Real.exp (η * (x - μ))) =
      fun x : ℝ => Real.exp (-(η * μ)) * Real.exp (η * x) := by
    ext x
    rw [← Real.exp_add]
    ring_nf
  have hmgf : (∫ x : ℝ, Real.exp (η * x) ∂gaussianReal μ 1) =
      Real.exp (μ * η + (1 : NNReal) * η ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := μ) (v := 1)) η
    simpa [mgf] using h
  rw [hfact, integral_const_mul, hmgf, ← Real.exp_add]
  apply le_of_eq
  congr 1
  norm_num
  ring
