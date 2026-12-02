import OMAStatements.S_mo_381907
import Mathlib

open OMA.S_mo_381907

theorem OMA.solution : type_of% @OMA.S_mo_381907.main := by
  intro n hn ⟨c, hprop, heq⟩
  have hclass : (Finset.univ.filter fun v => c v = c 0) = {0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hne
      exact hprop 0 v ⟨fun h => hne h.symm, Or.inl rfl⟩ hv.symm
    · rintro rfl; rfl
  have hc1 : (Finset.univ.filter fun v => c v = c 0).card = 1 := by rw [hclass]; rfl
  have hle : ∀ j : Fin 4, (Finset.univ.filter fun v => c v = j).card ≤ 2 := by
    intro j
    have := heq j (c 0)
    omega
  have hsum := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Fin.sum_univ_four, Finset.card_univ, Fintype.card_fin] at hsum
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  have h3 := hle 3
  rcases (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) (c 0) with h | h | h | h <;>
    rw [h] at hc1 <;> omega
