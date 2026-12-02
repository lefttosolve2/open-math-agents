import OMAStatements.S_mo_251971
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971.main) := by
  intro h
  have hL : OMA.S_mo_251971.IsLatin (fun i : Fin 0 => fun _ : Fin 0 => i) :=
    ⟨fun i => i.elim0, fun j => j.elim0⟩
  have hF : OMA.S_mo_251971.FrobeniusPattern
      (OMA.S_mo_251971.tableDet (fun i : Fin 0 => fun _ : Fin 0 => i)) := by
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    unfold OMA.S_mo_251971.tableDet
    erw [Matrix.det_fin_zero]
    simp
  obtain ⟨σ, G, _⟩ := h 0 _ hL hF
  let _ := G
  exact Fin.elim0 (1 : Fin 0)
