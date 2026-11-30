import FormalConjectures.WrittenOnTheWallII.Test

open Polynomial Matrix SimpleGraph WrittenOnTheWallII.Test Multiset Fin

namespace OMA

def M : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 0, 0, 0, 1;
     1, 0, 1, 0, 0, 0;
     0, 1, 0, 1, 0, 0;
     0, 0, 1, 0, 1, 0;
     0, 0, 0, 1, 0, 1;
     1, 0, 0, 0, 1, 0]

lemma a : C6.adjMatrix ℝ = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, adjMatrix_apply, cycleGraph_adj] <;> decide

lemma L : M.charpoly = (({2, -2, 1, 1, -1, -1} : Multiset ℝ).map (X - C ·)).prod := by
  have h : M.charmatrix =
      !![X, -1, 0, 0, 0, -1;
         -1, X, -1, 0, 0, 0;
         0, -1, X, -1, 0, 0;
         0, 0, -1, X, -1, 0;
         0, 0, 0, -1, X, -1;
         -1, 0, 0, 0, -1, (X : ℝ[X])] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  rw [charpoly, h]
  simp [det_succ_row_zero, sum_univ_succ, succAbove, map_ofNat]
  ring

end OMA

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_cvetkovic := by
  unfold cvetkovic
  rw [OMA.a, OMA.L, roots_multiset_prod_X_sub_C]
  simp [countP_eq_card_filter, filter_singleton]
