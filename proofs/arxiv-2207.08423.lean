import OMAStatements.S_arxiv_2207_08423
import Mathlib

/-!
The two pairs of arguments are exchanged by `t ↦ 1 - t`, and the shifted Legendre polynomial of
degree `k` changes by the sign `(-1) ^ k` under this reflection (Mathlib's
`Polynomial.shiftedLegendre_eval_symm`). The two signs cancel in each product, so the kernels
agree term by term.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b _ _ hh _ _
  have hne : 2 * h ≠ 0 := by positivity
  have e1 : 1 - (h + a) / (2 * h) = (h - a) / (2 * h) := by
    rw [show h - a = 2 * h - (h + a) by ring, sub_div (2 * h) (h + a) (2 * h), div_self hne]
  have e2 : 1 - (h - b) / (2 * h) = (h + b) / (2 * h) := by
    rw [show h + b = 2 * h - (h - b) by ring, sub_div (2 * h) (h - b) (2 * h), div_self hne]
  unfold OMA.S_arxiv_2207_08423.kernel
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : ∀ t : ℝ, Polynomial.aeval (1 - t) (Polynomial.shiftedLegendre k) =
      (-1) ^ k * Polynomial.aeval t (Polynomial.shiftedLegendre k) := by
    intro t
    have h0 := Polynomial.shiftedLegendre_eval_symm k (1 - t)
    rwa [sub_sub_cancel] at h0
  have hsq : ((-1 : ℝ) ^ k) * ((-1) ^ k) = 1 := by
    rw [← mul_pow]
    norm_num
  unfold OMA.S_arxiv_2207_08423.legendre
  rw [hs ((h - a) / (2 * h)), hs ((h + b) / (2 * h)), e2, e1]
  linear_combination (2 * (k : ℝ) + 1) *
    Polynomial.aeval ((h - a) / (2 * h)) (Polynomial.shiftedLegendre k) *
    Polynomial.aeval ((h + b) / (2 * h)) (Polynomial.shiftedLegendre k) * hsq
