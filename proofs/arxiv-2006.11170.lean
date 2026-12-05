import OMAStatements.S_arxiv_2006_11170
import Mathlib

open ProbabilityTheory MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro δ hδ μ η hη
  have h1 : (fun x => Real.exp (η * (x - μ))) = fun x => Real.exp (-(η * μ)) * Real.exp (η * x) := by
    funext x; rw [← Real.exp_add]; ring_nf
  rw [h1, integral_const_mul]
  have h2 : (∫ x, Real.exp (η * x) ∂gaussianReal μ 1) = Real.exp (μ * η + (1 : NNReal) * η ^ 2 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := 1)) η
    rw [← this]; rfl
  rw [h2, ← Real.exp_add]
  apply le_of_eq; congr 1; push_cast; ring
