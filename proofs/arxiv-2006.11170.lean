import OMAStatements.S_arxiv_2006_11170
import Mathlib

/-!
The integral is the moment generating function of a Gaussian with mean `μ` and variance one,
evaluated at `η` and multiplied by `exp (-(η μ))`: it equals `exp (η ^ 2 / 2)` exactly.
-/

open ProbabilityTheory MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro δ _ μ η _
  have h1 : ∀ x : ℝ, Real.exp (η * (x - μ)) = Real.exp (-(η * μ)) * Real.exp (η * x) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : ∫ x, Real.exp (η * x) ∂gaussianReal μ 1
      = Real.exp (μ * η + ((1 : NNReal) : ℝ) * η ^ 2 / 2) :=
    congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := 1)) η
  simp only [h1]
  rw [integral_const_mul, h2, ← Real.exp_add]
  apply le_of_eq
  congr 1
  push_cast
  ring
