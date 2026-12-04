import OMAStatements.S_arxiv_1907_09722
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  intro m
  unfold OMA.S_arxiv_1907_09722.starNearChromatic
  rw [Finset.sum_powerset_apply_card (f := fun k => C (((-1 : ℚ) ^ k + 1) / 2) * X (k + 1) * X 1 ^ (m - k))]
  rw [Finset.card_univ, Fintype.card_fin, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rcases Nat.even_or_odd k with h | h
  · rw [if_pos h, h.neg_one_pow, nsmul_eq_mul]
    simp only [map_natCast]
    norm_num
    ring
  · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]
    simp
