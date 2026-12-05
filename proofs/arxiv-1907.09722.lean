import OMAStatements.S_arxiv_1907_09722
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  intro m
  unfold OMA.S_arxiv_1907_09722.starNearChromatic
  have h := Finset.sum_powerset_apply_card (α := MvPolynomial ℕ ℚ)
    (fun r => C (((-1 : ℚ) ^ r + 1) / 2) * X (r + 1) * X 1 ^ (m - r))
    (x := (Finset.univ : Finset (Fin m)))
  rw [h, Finset.sum_filter]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with hr
  · rw [hr.neg_one_pow]
    norm_num [nsmul_eq_mul, mul_assoc]
  · rw [Nat.not_even_iff_odd] at hr
    rw [hr.neg_one_pow]
    simp
