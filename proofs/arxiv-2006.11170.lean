import OMAStatements.S_arxiv_2006_11170

open OMA.S_arxiv_2006_11170
open ProbabilityTheory MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro δ _ μ η _
  have h1 : (fun x => Real.exp (η * (x - μ))) = fun x => Real.exp (-(η * μ)) * Real.exp (η * x) := by
    ext x
    rw [← Real.exp_add]
    ring_nf
  rw [h1, integral_const_mul]
  have hmgf := congrFun (mgf_id_gaussianReal (μ := μ) (v := 1)) η
  simp only [mgf, id_eq, NNReal.coe_one, one_mul] at hmgf
  rw [hmgf, ← Real.exp_add]
  apply le_of_eq
  congr 1
  ring
