import OMAStatements.S_mo_406096

theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  refine ⟨?_, ?_⟩
  · have h_ab : (p + 1) / p ≤ OMA.S_mo_406096.abundance p k := by
      have hsub : {0, 1} ⊆ Finset.range (k + 1) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [Finset.mem_range] <;> omega
      have hle : ∑ j ∈ ({0, 1} : Finset ℕ), (p⁻¹) ^ j ≤ OMA.S_mo_406096.abundance p k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _
        positivity
      have h01 : ∑ j ∈ ({0, 1} : Finset ℕ), (p⁻¹) ^ j = (p + 1) / p := by
        simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
          Finset.sum_singleton, pow_zero, pow_one]
        field_simp
      linarith
    have hbase : 1 ≤ OMA.S_mo_406096.abundance p k * (p / (p + 1)) := by
      have hpos : 0 < p / (p + 1) := by positivity
      calc (1 : ℝ) = ((p + 1) / p) * (p / (p + 1)) := by field_simp
        _ ≤ OMA.S_mo_406096.abundance p k * (p / (p + 1)) :=
          mul_le_mul_of_nonneg_right h_ab hpos.le
    apply monotone_nat_of_le_succ
    intro n
    dsimp [OMA.S_mo_406096.bound]
    have hcoeff : 0 ≤ 2 * p / (p + 1) := by positivity
    apply mul_le_mul_of_nonneg_left _ hcoeff
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg (by linarith) n) hbase
  · simp [OMA.S_mo_406096.bound]
