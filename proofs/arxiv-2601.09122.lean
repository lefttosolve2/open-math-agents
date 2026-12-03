import OMAStatements.S_arxiv_2601_09122
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122.main := by
  intro p k v
  have h1 : (∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)|) = (∑ i, |v i|) ^ k := by
    simp_rw [Finset.abs_prod]
    rw [← Fin.prod_const, Finset.prod_univ_sum]
    simp
  have hcs : (∑ i, |v i|) ≤ Real.sqrt p * Real.sqrt (∑ i : Fin p, v i ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => |v i|)
    simpa [sq_abs] using h
  have hp : (p : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt p ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [h1, hp, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hcs k
