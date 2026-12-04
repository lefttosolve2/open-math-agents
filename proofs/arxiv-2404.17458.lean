import OMAStatements.S_arxiv_2404_17458
import Mathlib

namespace OMA.P_arxiv_2404_17458

open OMA.S_arxiv_2404_17458
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  have hfirst : ∀ u v : E → ℝ, faceForm edge u v = 2 * ∑ e : E, u e * shear edge v e := by
    intro u v
    have hsum : (∑ e : E, u e * shear edge v e) =
        ∑ f : F, ∑ j : Fin 3,
          u (edge (f, j)).1 * (v (edge (f, j + 2)).1 - v (edge (f, j + 1)).1) := by
      calc (∑ e : E, u e * shear edge v e)
          = ∑ e : E, ∑ side : Bool,
              u e * (v (edge ((edge.symm (e, side)).1, (edge.symm (e, side)).2 + 2)).1 -
                v (edge ((edge.symm (e, side)).1, (edge.symm (e, side)).2 + 1)).1) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            unfold shear
            rw [Finset.mul_sum]
        _ = ∑ eb : E × Bool,
              u eb.1 * (v (edge ((edge.symm eb).1, (edge.symm eb).2 + 2)).1 -
                v (edge ((edge.symm eb).1, (edge.symm eb).2 + 1)).1) := by
            rw [Fintype.sum_prod_type]
        _ = ∑ p : F × Fin 3,
              u (edge p).1 * (v (edge (p.1, p.2 + 2)).1 - v (edge (p.1, p.2 + 1)).1) := by
            rw [← Equiv.sum_comp edge]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp
        _ = ∑ f : F, ∑ j : Fin 3,
              u (edge (f, j)).1 * (v (edge (f, j + 2)).1 - v (edge (f, j + 1)).1) := by
            rw [Fintype.sum_prod_type]
    rw [hsum]
    unfold faceForm
    have hneg : (∑ f : F, ∑ j : Fin 3,
        u (edge (f, j)).1 * (v (edge (f, j + 1)).1 - v (edge (f, j + 2)).1)) =
        -(∑ f : F, ∑ j : Fin 3,
          u (edge (f, j)).1 * (v (edge (f, j + 2)).1 - v (edge (f, j + 1)).1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hneg]
    ring
  have hskew : faceForm edge a b = -faceForm edge b a := by
    unfold faceForm
    have hinner : ∀ f : F,
        (∑ j : Fin 3, a (edge (f, j)).1 * (b (edge (f, j + 1)).1 - b (edge (f, j + 2)).1)) =
        -(∑ j : Fin 3, b (edge (f, j)).1 * (a (edge (f, j + 1)).1 - a (edge (f, j + 2)).1)) := by
      intro f
      simp only [Fin.sum_univ_three, Fin.reduceAdd]
      ring
    simp_rw [hinner, Finset.sum_neg_distrib]
    ring
  exact ⟨hfirst a b, by rw [hskew, hfirst b a]; ring⟩

end OMA.P_arxiv_2404_17458

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main :=
  OMA.P_arxiv_2404_17458.solution
