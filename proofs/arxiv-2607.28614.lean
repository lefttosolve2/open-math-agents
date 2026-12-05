import OMAStatements.S_arxiv_2607_28614

namespace OMA.P_arxiv_2607_28614

open OMA.S_arxiv_2607_28614

theorem solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp _ ht hs x
  have hts : t + s ≠ 0 := by linarith
  have hden : t + s - (2 * p - 1) * t ≠ 0 := by
    have hp1 : p ≤ 1 := hp.2
    nlinarith
  have h01 : Matrix.mulVec (driftMatrix p t s) x + driftOffset l t s = 0 ↔
      (((2 * p - 1) * t / (t + s) - 1) * x 0 + (2 * l - 1) * t * s / (t + s) = 0 ∧
       ((2 * p - 1) * s / (t + s)) * x 0 - x 1 + (2 * l - 1) * s ^ 2 / (t + s) = 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      driftMatrix, driftOffset, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, zero_mul, add_zero]
    constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
  have hvec : x = ![(2 * l - 1) * t * s / (t + s - (2 * p - 1) * t),
        (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)] ↔
      (x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) ∧
       x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  rw [h01, hvec]
  constructor
  · rintro ⟨h0, h1⟩
    have hx0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      have hm : (t + s - (2 * p - 1) * t) * x 0 = (2 * l - 1) * t * s := by
        have h0' := congrArg (· * (t + s)) h0
        field_simp at h0'
        linarith
      exact eq_div_of_mul_eq hden (by linarith)
    refine ⟨hx0, ?_⟩
    rw [hx0] at h1
    have h1' : x 1 = (2 * p - 1) * s / (t + s) *
        ((2 * l - 1) * t * s / (t + s - (2 * p - 1) * t)) +
        (2 * l - 1) * s ^ 2 / (t + s) := by linarith
    rw [h1']
    field_simp
    ring
  · rintro ⟨hx0, hx1⟩
    rw [hx0, hx1]
    constructor <;> (field_simp; ring)

end OMA.P_arxiv_2607_28614

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main :=
  OMA.P_arxiv_2607_28614.solution
