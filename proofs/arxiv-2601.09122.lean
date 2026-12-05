import OMAStatements.S_arxiv_2601_09122
import Mathlib

/-!
The left-hand side is the `k`-th power of the sum of the `|v i|`. By the Cauchy–Schwarz inequality
this sum is at most `√p` times the Euclidean norm of `v`, and `p ^ (k / 2) = (√p) ^ k`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122.main := by
  intro p k v
  have h1 : (∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)|) = (∑ i : Fin p, |v i|) ^ k := by
    rw [Fintype.sum_pow]
    exact Finset.sum_congr rfl fun a _ => Finset.abs_prod _ _
  have h2 : (∑ i : Fin p, |v i|) ≤ Real.sqrt p * Real.sqrt (∑ i : Fin p, v i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg p)]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    calc (∑ i : Fin p, |v i|) ^ 2 = (∑ i : Fin p, (1 : ℝ) * |v i|) ^ 2 := by
          simp only [one_mul]
      _ ≤ (∑ i : Fin p, (1 : ℝ) ^ 2) * ∑ i : Fin p, |v i| ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (p : ℝ) * ∑ i : Fin p, v i ^ 2 := by simp [sq_abs]
  have h3 : (p : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt p ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [h1, h3, ← mul_pow]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) h2 k
