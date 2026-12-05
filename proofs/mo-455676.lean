import OMAStatements.S_mo_455676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  dsimp only
  have hpart : (Finset.univ.filter (fun i : Fin m => child i = true)).card +
      (Finset.univ.filter (fun i : Fin m => child i = false)).card = m := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin m))) (p := fun i => child i = true)
    have hneg : Finset.univ.filter (fun i : Fin m => ¬ child i = true) =
        Finset.univ.filter (fun i : Fin m => child i = false) := by
      ext i
      simp [Bool.not_eq_true]
    rw [hneg, Finset.card_univ, Fintype.card_fin] at h
    exact h
  exact ⟨hpart, fun hn => by omega⟩
