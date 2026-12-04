import OMAStatements.S_mo_455676
import Mathlib

-- The true-fibre and false-fibre of a Bool-valued map partition Fin m.
theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  have h : (Finset.univ.filter (fun i => child i = true)).card
      + (Finset.univ.filter (fun i => child i = false)).card = m := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => child i = true)
    simpa using this
  refine ⟨h, fun hn => ?_⟩
  show (Finset.univ.filter (fun i => child i = true)).card
      + (Finset.univ.filter (fun i => child i = false)).card < m + n
  omega
