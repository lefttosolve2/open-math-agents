import OMAStatements.S_arxiv_2404_17458
import Mathlib

open OMA.S_arxiv_2404_17458 in
theorem OMA.key {F E : Type*} [Fintype F] [Fintype E]
    (edge : F × Fin 3 ≃ E × Bool) (c : E → ℝ) (h : F × Fin 3 → ℝ) :
    ∑ e : E, c e * ∑ side : Bool, h (edge.symm (e, side))
      = ∑ p : F × Fin 3, c (edge p).1 * h p := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun e side => c e * h (edge.symm (e, side)))]
  rw [← Equiv.sum_comp edge.symm]
  refine Fintype.sum_congr _ _ (fun q => ?_)
  simp

open OMA.S_arxiv_2404_17458 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  have h1 : ∀ c d : E → ℝ, ∑ e : E, c e * shear edge d e
      = ∑ f : F, ∑ j : Fin 3, c (edge (f, j)).1 *
          (d (edge (f, j + 2)).1 - d (edge (f, j + 1)).1) := by
    intro c d
    unfold shear
    rw [OMA.key edge c (fun p => d (edge (p.1, p.2 + 2)).1 - d (edge (p.1, p.2 + 1)).1)]
    rw [Fintype.sum_prod_type]
  unfold faceForm
  constructor
  · rw [h1]
    rw [show (-2 : ℝ) = 2 * (-1) by norm_num, mul_assoc]
    congr 1
    rw [neg_one_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  · rw [h1]
    congr 1
    refine Finset.sum_congr rfl (fun f _ => ?_)
    simp only [Fin.sum_univ_three]
    have e1 : (0 : Fin 3) + 1 = 1 := by decide
    have e2 : (0 : Fin 3) + 2 = 2 := by decide
    have e3 : (1 : Fin 3) + 1 = 2 := by decide
    have e4 : (1 : Fin 3) + 2 = 0 := by decide
    have e5 : (2 : Fin 3) + 1 = 0 := by decide
    have e6 : (2 : Fin 3) + 2 = 1 := by decide
    rw [e1, e2, e3, e4, e5, e6]
    ring
