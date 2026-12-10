import OMAStatements.S_arxiv_1812_00047
import Mathlib

/-!
Each factor equals (1/2) * (-(1/(2 y)) + 1/(2 x)). Pull out (1/2)^n, expand the product of
binomials with `Finset.prod_add`, and collect the signs with `Finset.prod_neg`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_00047.main := by
  intro K _ _ n x y hx hy
  have key : ∀ i, (y i - x i) / (4 * x i * y i)
      = (1 / 2 : K) * (-(1 / (2 * y i)) + 1 / (2 * x i)) := by
    intro i
    linear_combination (1 / 4 * (x i)⁻¹) * mul_inv_cancel₀ (hy i)
      - (1 / 4 * (y i)⁻¹) * mul_inv_cancel₀ (hx i)
  rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_add]
  congr 1
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.prod_neg]
  ring
