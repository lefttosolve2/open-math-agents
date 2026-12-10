import OMAStatements.S_arxiv_1812_00047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_00047.main := by
  intro K _ _ n x y hx hy
  have h1 : ∀ i, (y i - x i) / (4 * x i * y i) =
      (1 / 2 : K) * ((1 : K) / (2 * x i) - (1 : K) / (2 * y i)) := by
    intro i
    have := hx i
    have := hy i
    field_simp
    ring
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_sub]
