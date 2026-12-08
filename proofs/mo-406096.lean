import OMAStatements.S_mo_406096

open OMA.S_mo_406096

theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_range]
    rcases hi with rfl | rfl <;> omega
  have hsum : 1 + p⁻¹ ≤ abundance p k := by
    calc
      1 + p⁻¹ = ∑ j ∈ ({0, 1} : Finset ℕ), (p⁻¹) ^ j := by simp
      _ ≤ ∑ j ∈ Finset.range (k + 1), (p⁻¹) ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i hi hi'
        positivity
      _ = abundance p k := rfl
  have hid : (1 + p⁻¹) * (p / (p + 1)) = 1 := by
    have hp0 : p ≠ 0 := ne_of_gt hp
    have hp10 : p + 1 ≠ 0 := by positivity
    field_simp [hp0, hp10] <;> ring
  have hq : 1 ≤ abundance p k * (p / (p + 1)) := by
    calc
      1 = (1 + p⁻¹) * (p / (p + 1)) := hid.symm
      _ ≤ abundance p k * (p / (p + 1)) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    unfold bound
    have hq0 : 0 ≤ abundance p k * (p / (p + 1)) := zero_le_one.trans hq
    have hpow :
        (abundance p k * (p / (p + 1))) ^ n ≤
          (abundance p k * (p / (p + 1))) ^ (n + 1) := by
      calc
        (abundance p k * (p / (p + 1))) ^ n =
            (abundance p k * (p / (p + 1))) ^ n * 1 := by rw [mul_one]
        _ ≤ (abundance p k * (p / (p + 1))) ^ n *
            (abundance p k * (p / (p + 1))) :=
          mul_le_mul_of_nonneg_left hq (pow_nonneg hq0 n)
        _ = (abundance p k * (p / (p + 1))) ^ (n + 1) := by rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  · simp [bound]
