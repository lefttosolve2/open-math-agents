import OMAStatements.S_mo_455676
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child count₁ count₂
  have e : count₁ + count₂ = m := by
    simp only [count₁, count₂]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin m => child i = true)
    simpa using this
  exact ⟨e, fun hn => by omega⟩
