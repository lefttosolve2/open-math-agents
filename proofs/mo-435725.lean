import OMAStatements.S_mo_435725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hσ
  have key : ∀ w, 2 * (∑ x, p x) + (D w (σ w) - p w - p (σ w)) ≤ ∑ x, D x (σ x) := by
    intro w
    have h1 : D w (σ w) - p w - p (σ w) ≤ ∑ x, (D x (σ x) - p x - p (σ x)) :=
      Finset.single_le_sum (f := fun x => D x (σ x) - p x - p (σ x))
        (fun x _ => by linarith [hp x (σ x)]) (Finset.mem_univ w)
    have h2 : ∑ x, (D x (σ x) - p x - p (σ x)) =
        ∑ x, D x (σ x) - ∑ x, p x - ∑ x, p (σ x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h3 : ∑ x, p (σ x) = ∑ x, p x := Equiv.sum_comp σ p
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
