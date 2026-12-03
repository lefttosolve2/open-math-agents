import OMAStatements.S_arxiv_2601_09122
import Mathlib

namespace OMA.P2601

open scoped BigOperators

/-- The sum over all index tuples of the absolute value of the product is the
kth power of the 1-norm. -/
lemma sum_abs_prod (p k : ℕ) (v : Fin p → ℝ) :
    (∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)|) = (∑ i : Fin p, |v i|) ^ k := by
  rw [Finset.sum_pow']
  simp only [Finset.abs_prod, Fintype.piFinset_univ]

/-- Cauchy-Schwarz: the 1-norm is at most sqrt p times the 2-norm. -/
lemma sum_abs_le (p : ℕ) (v : Fin p → ℝ) :
    (∑ i : Fin p, |v i|) ≤ Real.sqrt p * Real.sqrt (∑ i : Fin p, v i ^ 2) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg p)]
  apply Real.le_sqrt_of_sq_le
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p)))
    (f := fun i => |v i|)
  simpa [sq_abs] using h

/-- The kth power of sqrt p is p to the k/2. -/
lemma sqrt_pow_eq (p k : ℕ) : (Real.sqrt p) ^ k = (p : ℝ) ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  congr 1
  ring

end OMA.P2601

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122.main := by
  intro p k v
  rw [OMA.P2601.sum_abs_prod, ← OMA.P2601.sqrt_pow_eq, ← mul_pow]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (OMA.P2601.sum_abs_le p v) k
