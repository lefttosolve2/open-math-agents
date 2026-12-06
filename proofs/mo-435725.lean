import OMAStatements.S_mo_435725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hσ
  classical
  have key : ∀ w, 2 * (∑ x, p x) - p w - p (σ w) + D w (σ w) ≤ ∑ x, D x (σ x) := by
    intro w
    have h1 : ∑ x, (p x + p (σ x)) = 2 * ∑ x, p x := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ p]; ring
    have h2 := Finset.sum_le_sum (s := Finset.univ.erase w) (fun x _ => hp x (σ x))
    have h3 := Finset.add_sum_erase Finset.univ (fun x => p x + p (σ x)) (Finset.mem_univ w)
    have h4 := Finset.add_sum_erase Finset.univ (fun x => D x (σ x)) (Finset.mem_univ w)
    linarith
  constructor
  · intro h
    have := key u
    rw [h] at this
    linarith
  · intro h
    have := key v
    rw [h, hD v u] at this
    linarith
