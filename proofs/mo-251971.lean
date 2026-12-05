import OMAStatements.S_mo_251971
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971.main) := by
  intro h
  have hL : OMA.S_mo_251971.IsLatin (fun (i : Fin 0) (_ : Fin 0) => i) :=
    ⟨fun i => i.elim0, fun j => j.elim0⟩
  have hF : OMA.S_mo_251971.FrobeniusPattern
      (OMA.S_mo_251971.tableDet (fun (i : Fin 0) (_ : Fin 0) => i)) := by
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    exact Matrix.det_isEmpty.trans (by rw [Finset.univ_eq_empty, Finset.prod_empty])
  obtain ⟨σ, G, _⟩ := h 0 _ hL hF
  exact (G.one).elim0
