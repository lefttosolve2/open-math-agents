import OMAStatements.S_mo_339145
import Mathlib

open OMA.S_mo_339145

theorem S8_cost_split {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    rankOneCost A y = rankOneCost (symmetricPart A) y +
      ∑ i, ∑ j, ((A i j - A j i) / 2) ^ 2 := by
  set g : Fin n → Fin n → ℝ := fun i j => (A i j - y i * y j) ^ 2 -
    ((A i j + A j i) / 2 - y i * y j) ^ 2 - ((A i j - A j i) / 2) ^ 2 with hg
  have h1 : ∑ i, ∑ j, g i j = ∑ i, ∑ j, g j i := Finset.sum_comm
  have h2 : ∑ i, ∑ j, (g i j + g j i) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    simp only [hg]; ring
  simp only [Finset.sum_add_distrib] at h2
  have h3 : ∑ i, ∑ j, g i j = 0 := by linarith
  simp only [hg, Finset.sum_sub_distrib] at h3
  unfold rankOneCost symmetricPart
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_339145.main := by
  intro n A x
  constructor
  · intro h y
    have := h y
    rw [S8_cost_split A x, S8_cost_split A y] at this
    linarith
  · intro h y
    have := h y
    rw [S8_cost_split A x, S8_cost_split A y]
    linarith
