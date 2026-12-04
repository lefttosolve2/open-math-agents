import OMAStatements.S_mo_455676
import Mathlib

open MeasureTheory Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child count₁ count₂
  have h : count₁ + count₂ = m := by
    simp only [count₁, count₂]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => child i = true)
    simp only [Bool.not_eq_true] at this
    rw [this, Finset.card_univ, Fintype.card_fin]
  exact ⟨h, fun hn => by omega⟩
