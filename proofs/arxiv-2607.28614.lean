import OMAStatements.S_arxiv_2607_28614
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp hl ht hs x
  obtain ⟨hp0, hp1⟩ := hp
  have hts : 0 < t + s := by linarith
  have hD : 0 < t + s - (2 * p - 1) * t := by nlinarith
  have key : Matrix.mulVec (OMA.S_arxiv_2607_28614.driftMatrix p t s) x
      + OMA.S_arxiv_2607_28614.driftOffset l t s = 0 ↔
      (((2 * p - 1) * t / (t + s) - 1) * x 0 + (2 * l - 1) * t * s / (t + s) = 0 ∧
       (2 * p - 1) * s / (t + s) * x 0 + -1 * x 1 + (2 * l - 1) * s ^ 2 / (t + s) = 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [OMA.S_arxiv_2607_28614.driftMatrix, OMA.S_arxiv_2607_28614.driftOffset,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key2 : x = ![(2 * l - 1) * t * s / (t + s - (2 * p - 1) * t),
            (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)] ↔
      (x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) ∧
       x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  rw [key, key2]
  constructor
  · rintro ⟨h0, h1⟩
    have e0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD.ne']
      field_simp at h0
      linarith
    refine ⟨e0, ?_⟩
    rw [e0] at h1
    rw [eq_div_iff hD.ne']
    field_simp at h1
    nlinarith
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    constructor
    · field_simp
      ring
    · field_simp
      ring
