import OMAStatements.S_mo_265674
import Mathlib

open OMA.S_mo_265674

theorem OMA.solution : type_of% @OMA.S_mo_265674.main := by
  intro n m p q A B b C D γ
  refine ⟨Matrix.of fun i j => Fin.addCases (fun i' : Fin (p + q) =>
      Fin.addCases (fun r => A r j) (fun r => C r j) i') (fun r => -C r j) i,
    Matrix.of fun i j => Fin.addCases (fun i' : Fin (p + q) =>
      Fin.addCases (fun r => B r j) (fun r => D r j) i') (fun r => -D r j) i,
    Fin.append (Fin.append b γ) (-γ), ?_⟩
  ext ⟨x, y⟩
  simp only [feas, Set.mem_setOf_eq, Pi.le_def, funext_iff, Fin.forall_fin_add,
    Pi.add_apply, Matrix.mulVec, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
    Fin.append_left, Fin.append_right, Pi.neg_apply, dotProduct, neg_mul,
    Finset.sum_neg_distrib]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun i => (h2 i).le⟩, fun i => ?_⟩
    have := h2 i
    linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun i => le_antisymm (h2 i) ?_⟩
    have := h3 i
    linarith
