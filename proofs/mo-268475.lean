import OMAStatements.S_mo_268475
import Mathlib.Tactic

namespace OMA.P_mo_268475

open OMA.S_mo_268475

private lemma quad_coeff_one {k : Type} [Field k] (f : Fin 3 → k) :
    quad f ![1, 1] - quad f ![1, 0] - quad f ![0, 1] = f 1 := by
  simp only [quad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj (1 : Fin 3), ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun φ : (Fin 3 → k) →ₗ[k] k => φ ![0, 1, 0]) h0
    simp at h1
  · intro g f f' hquad
    change f' 1 = f 1
    rw [← quad_coeff_one f', hquad ![1, 1], hquad ![1, 0], hquad ![0, 1]]
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.2
    have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
    simp only [quad, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination f 1 * hdet +
      (f 0 * g.1 0 0 * g.1 1 0 + f 1 * g.1 0 1 * g.1 1 0 + f 2 * g.1 0 1 * g.1 1 1) * htwo

end OMA.P_mo_268475

theorem OMA.solution : type_of% @OMA.S_mo_268475.main :=
  OMA.P_mo_268475.solution
