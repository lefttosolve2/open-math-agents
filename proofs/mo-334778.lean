import OMAStatements.S_mo_334778

open Polynomial OMA.S_mo_334778

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ
  let A := phaseMatrix N M β θ
  let P := (X : Polynomial ℂ) ^ k %ₘ A.charpoly
  change (A ^ k).trace = ∑ j ∈ Finset.range N, P.coeff j * (A ^ j).trace
  cases N with
  | zero => simp [Matrix.trace]
  | succ n =>
    have hdeg : A.charpoly.natDegree = n + 1 := by simp
    have hne : A.charpoly ≠ 1 := by
      intro h
      rw [h, natDegree_one] at hdeg
      omega
    have hP : P.natDegree < n + 1 := by
      rw [← hdeg]
      exact natDegree_modByMonic_lt _ A.charpoly_monic hne
    have hA := A.pow_eq_aeval_mod_charpoly k
    change A ^ k = aeval A P at hA
    have hsum := congrArg (aeval A) (P.as_sum_range_C_mul_X_pow' hP)
    rw [hA, hsum]
    simp only [map_sum, map_mul, map_pow, aeval_X, aeval_C, Matrix.trace_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [← Algebra.smul_def, Matrix.trace_smul]; rfl)
