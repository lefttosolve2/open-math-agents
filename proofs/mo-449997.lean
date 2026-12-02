import OMAStatements.S_mo_449997
/- References:
Pritam Majumder, Regarding rigid graphs in the plane, MathOverflow, 2023, https://mathoverflow.net/questions/449997
-/

open OMA.S_mo_449997

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449997.main) := by
  intro h
  have hVac : ∀ e ∈ (⊥ : SimpleGraph (Fin 2)).edgeSet,
      HasTwoEdgeDisjointSpanningTrees (doubled (⊥ : SimpleGraph (Fin 2)) e) := by
    simp
  have hRigid := (h 2 ⊥).mpr hVac
  have hBound := hRigid 0 (fun _ => ⊥) (fun i => Fin.elim0 i) (by simp)
  norm_num at hBound
