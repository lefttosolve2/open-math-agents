import OMAStatements.S_mo_435725
import Mathlib

open OMA.S_mo_435725

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V instFintype D hD p hp U u v hgap σ hsum
  have hge : ∀ {a b : V}, σ a = b →
      2 * (∑ x, p x) + (D a b - p a - p b) ≤ ∑ x, D x (σ x) := by
    intro a b hab
    have hnonneg : ∀ x, 0 ≤ D x (σ x) - (p x + p (σ x)) := by
      intro x
      linarith [hp x (σ x)]
    have hterm : D a b - (p a + p b) ≤
        ∑ x, (D x (σ x) - (p x + p (σ x))) := by
      have hs := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun x => D x (σ x) - (p x + p (σ x)))
        (fun x _ => hnonneg x) (Finset.mem_univ a)
      simpa [hab] using hs
    have hsum_excess :
        (∑ x, (D x (σ x) - (p x + p (σ x)))) =
          (∑ x, D x (σ x)) - ∑ x, (p x + p (σ x)) := by
      rw [Finset.sum_sub_distrib]
    have hperm : (∑ x, p (σ x)) = ∑ x, p x := by
      simpa using (Equiv.sum_comp σ p)
    have hA : (∑ x, (p x + p (σ x))) = 2 * (∑ x, p x) := by
      rw [Finset.sum_add_distrib, hperm]
      ring
    linarith
  constructor
  · intro hσu
    have h := hge hσu
    have hU : U < 2 * (∑ x, p x) + (D u v - p u - p v) := by
      linarith
    linarith
  · intro hσv
    have h := hge hσv
    have hC : D v u - p v - p u = D u v - p u - p v := by
      rw [hD v u]
      ring
    have h' : 2 * (∑ x, p x) + (D u v - p u - p v) ≤ ∑ x, D x (σ x) := by
      linarith
    have hU : U < 2 * (∑ x, p x) + (D u v - p u - p v) := by
      linarith
    linarith
