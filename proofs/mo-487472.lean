import OMAStatements.S_mo_487472
import Mathlib

open OMA.S_mo_487472 in
theorem OMA.key_mo_487472 (p : ℕ) [Fact p.Prime] (d : ZMod p) (n : ℕ) (c : Fin n → ZMod p)
    (x0 : ZMod p) : x0 ∈ S p d n c ↔ ∀ i, x0 + c i ≠ 0 ∨ c i ^ 2 = d := by
  constructor
  · rintro ⟨x, hx⟩ i
    by_cases hz : x0 + c i = 0
    · right
      have h := hx i
      linear_combination h - (x i - c i) * hz
    · left; exact hz
  · intro h
    refine ⟨fun i => if x0 + c i = 0 then 0 else (c i * x0 + d) / (x0 + c i), ?_⟩
    intro i
    by_cases hz : x0 + c i = 0
    · simp only [hz, if_true]
      rcases h i with h1 | h1
      · exact absurd hz h1
      · linear_combination (-c i) * hz + h1
    · simp only [hz, if_false]
      have hq : (c i * x0 + d) / (x0 + c i) * (x0 + c i) = c i * x0 + d :=
        div_mul_cancel₀ _ hz
      linear_combination hq

open OMA.S_mo_487472 in
theorem OMA.solution : type_of% @OMA.S_mo_487472.main := by
  intro p _ d n c
  have hRS : ∀ x, x ∈ R p d → x ∈ S p d n c := by
    intro x hx
    rw [OMA.key_mo_487472]
    intro i
    by_cases hz : x + c i = 0
    · right
      have hx' : x ^ 2 = d := hx
      have : x = - c i := eq_neg_of_add_eq_zero_left hz
      rw [← hx', this]; ring
    · left; exact hz
  constructor
  · intro hSR y hy
    have hyS : y ∉ S p d n c := by rw [hSR]; exact hy
    rw [OMA.key_mo_487472] at hyS
    push_neg at hyS
    obtain ⟨i, h1, h2⟩ := hyS
    exact ⟨i, eq_neg_of_add_eq_zero_left h1, h2⟩
  · intro h
    ext x
    constructor
    · intro hxS
      by_contra hxR
      obtain ⟨i, h1, h2⟩ := h x hxR
      rw [OMA.key_mo_487472] at hxS
      rcases hxS i with h3 | h3
      · exact h3 (by rw [h1]; ring)
      · exact h2 h3
    · exact hRS x
