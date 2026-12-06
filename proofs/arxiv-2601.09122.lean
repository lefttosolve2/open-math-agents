import OMAStatements.S_arxiv_2601_09122

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122.main := by
  intro p k v
  have hsum : (∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)|) = (∑ i : Fin p, |v i|) ^ k := by
    have h1 : ∀ a : Fin k → Fin p, |∏ j : Fin k, v (a j)| = ∏ j : Fin k, |v (a j)| := fun a =>
      Finset.abs_prod Finset.univ (fun j => v (a j))
    simp_rw [h1]
    rw [← Fintype.sum_pow (fun i : Fin p => |v i|) k]
  rw [hsum]
  have hcs_sq : (∑ i : Fin p, |v i|) ^ 2 ≤ (p : ℝ) * ∑ i : Fin p, v i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p))) (f := fun i => |v i|)
    simpa [Finset.card_univ, Fintype.card_fin, sq_abs] using h
  have hcs : (∑ i : Fin p, |v i|) ≤ Real.sqrt (p : ℝ) * Real.sqrt (∑ i : Fin p, v i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg p)]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hnonneg : 0 ≤ ∑ i : Fin p, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg (v i)
  have hpow := pow_le_pow_left₀ hnonneg hcs k
  rw [mul_pow] at hpow
  have hsqrt_pow : (Real.sqrt (p : ℝ)) ^ k = (p : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [hsqrt_pow] at hpow
  exact hpow
