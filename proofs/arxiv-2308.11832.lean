import OMAStatements.S_arxiv_2308_11832
import Mathlib

theorem OMA.aux {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : ℝ) (h : a * a + b * b = 1)
    (x y : V) :
    a • (a • x + b • y) + b • (b • x - a • y) = x ∧
    b • (a • x + b • y) - a • (b • x - a • y) = y := by
  constructor
  · have e : a • (a • x + b • y) + b • (b • x - a • y) = (a * a + b * b) • x := by
      simp only [smul_add, smul_sub, smul_smul, add_smul]
      rw [mul_comm b a]
      abel
    rw [e, h, one_smul]
  · have e : b • (a • x + b • y) - a • (b • x - a • y) = (a * a + b * b) • y := by
      simp only [smul_add, smul_sub, smul_smul, add_smul]
      rw [mul_comm b a]
      abel
    rw [e, h, one_smul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11832.main := by
  intro V _ _ Q h0 h2 Φ₂ Ψ
  have hs : Real.sqrt (4 - Q ^ 2) ^ 2 = 4 - Q ^ 2 := Real.sq_sqrt (by nlinarith)
  have hab : (Q / 2) * (Q / 2) + (Real.sqrt (4 - Q ^ 2) / 2) * (Real.sqrt (4 - Q ^ 2) / 2) = 1 := by
    nlinarith
  exact OMA.aux _ _ hab Φ₂ Ψ
