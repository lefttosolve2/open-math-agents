import OMAStatements.S_mo_455676

namespace OMA.P_mo_455676

theorem solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  have hsum : (Finset.univ.filter (fun i : Fin m => child i = true)).card +
      (Finset.univ.filter (fun i : Fin m => child i = false)).card = m := by
    have hfilt : Finset.univ.filter (fun i : Fin m => child i = false) =
        Finset.univ.filter (fun i : Fin m => ¬ (child i = true)) :=
      Finset.filter_congr fun i _ => by cases child i <;> decide
    rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_fin]
  exact ⟨hsum, fun hn => by omega⟩

end OMA.P_mo_455676

theorem OMA.solution : type_of% @OMA.S_mo_455676.main :=
  OMA.P_mo_455676.solution
