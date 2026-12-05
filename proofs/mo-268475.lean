import OMAStatements.S_mo_268475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun φ : (Fin 3 → k) →ₗ[k] k => φ ![0, 1, 0]) h
    simp at h0
  · intro g f f' h
    have h1 := h ![1, 1]
    have h2 := h ![1, 0]
    have h3 := h ![0, 1]
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    have h2' : (2 : k) = 0 := CharTwo.two_eq_zero
    simp [OMA.S_mo_268475.quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2 h3
    show f' 1 = f 1
    linear_combination h1 - h2 - h3 + f 1 * hdet +
      (f 0 * g.1 0 0 * g.1 1 0 + f 2 * g.1 0 1 * g.1 1 1 + f 1 * g.1 0 1 * g.1 1 0) * h2'
