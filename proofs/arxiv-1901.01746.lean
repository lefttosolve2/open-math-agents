import OMAStatements.S_arxiv_1901_01746
import Mathlib

open OMA.S_arxiv_1901_01746

namespace OMA.P_arxiv_1901_01746
end OMA.P_arxiv_1901_01746

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01746.main := by
  intro F _ V _ _ q x y h
  -- (x + y)² = x² + xy + yx + y², and (x + y)² = q (x + y) = q x + q y = x² + y²
  have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := q) x y
  rw [h, map_zero] at hswap
  exact eq_neg_of_add_eq_zero_left hswap
