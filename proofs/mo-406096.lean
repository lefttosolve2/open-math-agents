import OMAStatements.S_mo_406096

theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  have hsubset : Finset.range 2 ⊆ Finset.range (k + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  have hsum : 1 + p⁻¹ ≤ OMA.S_mo_406096.abundance p k := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (p⁻¹)^j)
      hsubset (fun i _ _ => pow_nonneg (inv_nonneg.mpr hp.le) i)
    simpa [OMA.S_mo_406096.abundance, Finset.sum_range_succ] using H
  have hf : 0 < p / (p + 1) := by positivity
  have hbase : 1 ≤ OMA.S_mo_406096.abundance p k * (p / (p + 1)) := by
    calc
      1 = (1 + p⁻¹) * (p / (p + 1)) := by
        have hpos : p + 1 ≠ 0 := by positivity
        field_simp [hp.ne', hpos] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum hf.le
  constructor
  · intro m n hmn
    unfold OMA.S_mo_406096.bound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hmn) (by positivity)
  · simp [OMA.S_mo_406096.bound]
