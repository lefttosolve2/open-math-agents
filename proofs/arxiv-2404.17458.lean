import OMAStatements.S_arxiv_2404_17458
import Mathlib

namespace OMA.X_arxiv_2404_17458
open OMA.S_arxiv_2404_17458

theorem reindex {F E : Type*} [Fintype F] [Fintype E]
    (edge : F × Fin 3 ≃ E × Bool) (a b : E → ℝ) :
    ∑ e : E, a e * shear edge b e =
      ∑ f : F, ∑ j : Fin 3, a (edge (f, j)).1 *
        (b (edge (f, j + 2)).1 - b (edge (f, j + 1)).1) := by
  unfold shear
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← edge.symm.sum_comp]
  apply Fintype.sum_congr
  intro p
  simp

end OMA.X_arxiv_2404_17458

open OMA.S_arxiv_2404_17458 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  rw [OMA.X_arxiv_2404_17458.reindex, OMA.X_arxiv_2404_17458.reindex]
  unfold faceForm
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f _
    simp only [Fin.sum_univ_three]
    have h1 : (0 : Fin 3) + 1 = 1 := rfl
    have h2 : (0 : Fin 3) + 2 = 2 := rfl
    have h3 : (1 : Fin 3) + 1 = 2 := rfl
    have h4 : (1 : Fin 3) + 2 = 0 := rfl
    have h5 : (2 : Fin 3) + 1 = 0 := rfl
    have h6 : (2 : Fin 3) + 2 = 1 := rfl
    rw [h1, h2, h3, h4, h5, h6]
    ring
