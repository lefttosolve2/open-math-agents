import OMAStatements.S_mo_339145
import Mathlib

open OMA.S_mo_339145

theorem OMA.solution : type_of% @OMA.S_mo_339145.main := by
  intro n A x
  set c : ℝ := ∑ i, ∑ j, A i j ^ 2 - ∑ i, ∑ j, symmetricPart A i j ^ 2 with hc
  have key : ∀ y : Fin n → ℝ, rankOneCost A y = rankOneCost (symmetricPart A) y + c := by
    intro y
    have hanti : ∑ i, ∑ j, A j i * y i * y j = ∑ i, ∑ j, A i j * y i * y j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have hterm : ∀ i j, (A i j - y i * y j) ^ 2 =
        ((A i j + A j i) / 2 - y i * y j) ^ 2 + (A i j ^ 2 - ((A i j + A j i) / 2) ^ 2)
          + (A j i * y i * y j - A i j * y i * y j) := by
      intro i j; ring
    simp only [rankOneCost, symmetricPart, hc]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hanti]
    ring
  constructor
  · intro h y
    have := h y
    rw [key x, key y] at this
    linarith
  · intro h y
    have := h y
    rw [key x, key y]
    linarith
