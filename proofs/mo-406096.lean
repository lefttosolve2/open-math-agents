import OMAStatements.S_mo_406096

open OMA.S_mo_406096

theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  have hgeom : 1 + p⁻¹ ≤ abundance p k := by
    calc
      1 + p⁻¹ = ∑ j ∈ Finset.range 2, (p⁻¹)^j := by norm_num [Finset.sum_range_succ]
      _ ≤ abundance p k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
        intro i hi hi'
        exact pow_nonneg (inv_nonneg.mpr hp.le) _
  have he : (1 + p⁻¹) * (p/(p+1)) = 1 := by
    field_simp [hp.ne', (show p + 1 ≠ 0 by linarith)]
    <;> ring
  have hbase : 1 ≤ abundance p k * (p/(p+1)) := by
    calc
      1 = (1 + p⁻¹) * (p/(p+1)) := he.symm
      _ ≤ abundance p k * (p/(p+1)) := mul_le_mul_of_nonneg_right hgeom (by positivity)
  constructor
  · intro n m hnm
    unfold bound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hnm) (by positivity)
  · simp [bound]
