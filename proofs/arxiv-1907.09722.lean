import OMAStatements.S_arxiv_1907_09722
import Mathlib

/-!
The summand depends on the subset `s` only through its cardinality, so the sum over the powerset of
`Fin m` is the sum over `r = 0..m` of `m.choose r` times the summand at `r`. The coefficient
`((-1) ^ r + 1) / 2` is `1` for even `r` and `0` for odd `r`.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  intro m
  unfold OMA.S_arxiv_1907_09722.starNearChromatic
  rw [Finset.sum_powerset_apply_card
    (f := fun k => C (((-1 : ℚ) ^ k + 1) / 2) * X (k + 1) * X 1 ^ (m - k)),
    Finset.sum_filter, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · simp [h.neg_one_pow, nsmul_eq_mul, mul_assoc]
  · rw [Nat.not_even_iff_odd] at h
    simp [h.neg_one_pow]
