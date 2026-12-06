import OMAStatements.S_mo_420637
import Mathlib

/-!
Invertible matrices are Zariski dense (MvPolynomial.eq_of_eval_eq_on_gl), and they all lie in
the orbit of 1, so every matrix is in the closure of that orbit. Take v t = !![1, t; 0, 0]:
if g * v s = v t then the first row gives g 0 0 = 1 and g 0 0 * s = t, so s = t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420637.main := by
  have hall : ∀ v : OMA.S_mo_420637.Mat,
      v ∈ OMA.S_mo_420637.zariskiClosure (OMA.S_mo_420637.orbit 1) := by
    intro v f hf
    have hf0 : f = 0 := by
      apply MvPolynomial.eq_of_eval_eq_on_gl
      intro g
      rw [map_zero]
      apply hf
      rw [OMA.S_mo_420637.orbit]
      exact ⟨g, mul_one _⟩
    rw [hf0, map_zero]
  refine ⟨hall 0, fun t => !![1, t; 0, 0], fun t => hall _, ?_⟩
  intro s t hst
  rw [OMA.S_mo_420637.orbit] at hst
  obtain ⟨g, hg⟩ := hst
  have h00 := congrFun (congrFun hg 0) 0
  have h01 := congrFun (congrFun hg 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  linear_combination (-s) * h00 + h01
