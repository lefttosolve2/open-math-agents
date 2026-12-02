import OMAStatements.S_mo_265674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265674.main := by
  intro n m p q A B b C D γ
  refine ⟨Matrix.of fun i k => Fin.append (Fin.append (fun i => A i k) (fun i => C i k))
      (fun i => -C i k) i,
    Matrix.of fun i k => Fin.append (Fin.append (fun i => B i k) (fun i => D i k))
      (fun i => -D i k) i, Fin.append (Fin.append b γ) (-γ), ?_⟩
  ext ⟨x, y⟩
  simp only [OMA.S_mo_265674.feas, Set.mem_ofPred_eq]
  simp only [Pi.le_def, Pi.add_apply, Matrix.mulVec, dotProduct, funext_iff,
    Fin.forall_fin_add, Matrix.of_apply]
  simp [Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun i => (h2 i).le⟩, fun i => ?_⟩
    linarith [h2 i]
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun i => le_antisymm (h2 i) ?_⟩
    linarith [h3 i]
