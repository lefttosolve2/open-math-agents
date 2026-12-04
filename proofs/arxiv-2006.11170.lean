import OMAStatements.S_arxiv_2006_11170
import Mathlib

open ProbabilityTheory MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro δ hδ μ η hη
  have hmgf : (∫ x, Real.exp (η * (x - μ)) ∂gaussianReal μ 1) =
      Real.exp (η ^ 2 / 2) := by
    calc
      (∫ x, Real.exp (η * (x - μ)) ∂gaussianReal μ 1) =
          ∫ x, Real.exp (η * x) * Real.exp (-η * μ) ∂gaussianReal μ 1 := by
            apply integral_congr_ae
            filter_upwards [] with x
            rw [← Real.exp_add]
            congr 1
            ring
      _ = (∫ x, Real.exp (η * x) ∂gaussianReal μ 1) * Real.exp (-η * μ) := by
            exact integral_mul_const (Real.exp (-η * μ)) (fun x : ℝ => Real.exp (η * x))
      _ = Real.exp (η ^ 2 / 2) := by
            have hm := congrFun (mgf_id_gaussianReal (μ := μ) (v := 1)) η
            change (mgf id (gaussianReal μ 1) η) * Real.exp (-η * μ) = _
            rw [hm]
            rw [← Real.exp_add]
            congr 1
            ring
            simp_all
  rw [hmgf]
