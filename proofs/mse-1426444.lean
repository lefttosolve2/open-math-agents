import OMAStatements.S_mse_1426444
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1426444.main := by
  intro α A B C
  constructor
  · intro h c hc
    have hc' : c ∈ (A ∩ B) ∪ C := Or.inr hc
    rw [h] at hc'
    exact hc'.1
  · intro h
    ext x
    have hx := @h x
    simp only [Set.mem_union, Set.mem_inter_iff]
    tauto
