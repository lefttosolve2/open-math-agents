import OMAStatements.S_mo_435725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hσ
  let slack (x : V) := D x (σ x) - p x - p (σ x)
  have hnonneg (x : V) : 0 ≤ slack x := by
    dsimp [slack]
    linarith [hp x (σ x)]
  have hsum : (∑ x, slack x) ≤ U - 2 * ∑ x, p x := by
    dsimp [slack]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ p]
    linarith
  have bound (x : V) : slack x ≤ U - 2 * ∑ y, p y :=
    (Finset.single_le_sum (fun y _ => hnonneg y) (Finset.mem_univ x)).trans hsum
  constructor
  · intro huv
    have h := bound u
    dsimp [slack] at h
    rw [huv] at h
    linarith
  · intro hvu
    have h := bound v
    dsimp [slack] at h
    rw [hvu, hD v u] at h
    linarith
