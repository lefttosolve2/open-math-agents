import OMAStatements.S_arxiv_2404_17458
import Mathlib

open OMA.S_arxiv_2404_17458 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  have key : ∀ (a b : E → ℝ), ∑ e, a e * shear edge b e = ∑ f, ∑ j : Fin 3,
      a (edge (f, j)).1 * (b (edge (f, j + 2)).1 - b (edge (f, j + 1)).1) := by
    intro a b
    calc ∑ e, a e * shear edge b e
        = ∑ x : E × Bool, a x.1 * (b (edge ((edge.symm x).1, (edge.symm x).2 + 2)).1
            - b (edge ((edge.symm x).1, (edge.symm x).2 + 1)).1) := by
          rw [Fintype.sum_prod_type]
          simp only [shear, Finset.mul_sum]
      _ = ∑ y : F × Fin 3, a (edge y).1 * (b (edge (y.1, y.2 + 2)).1
            - b (edge (y.1, y.2 + 1)).1) := by
          rw [← edge.sum_comp]
          simp
      _ = _ := by rw [Fintype.sum_prod_type]
  have e1 : ((0 : Fin 3) + 1) = 1 := by decide
  have e2 : ((0 : Fin 3) + 2) = 2 := by decide
  have e3 : ((1 : Fin 3) + 1) = 2 := by decide
  have e4 : ((1 : Fin 3) + 2) = 0 := by decide
  have e5 : ((2 : Fin 3) + 1) = 0 := by decide
  have e6 : ((2 : Fin 3) + 2) = 1 := by decide
  rw [key, key]
  unfold faceForm
  simp only [Fin.sum_univ_three, e1, e2, e3, e4, e5, e6, Finset.mul_sum]
  constructor
  · apply Finset.sum_congr rfl; intro f _; ring
  · apply Finset.sum_congr rfl; intro f _; ring
