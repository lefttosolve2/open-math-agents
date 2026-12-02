import OMAStatements.S_mo_291946

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  have hS : ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) =
      ∑ j ∈ Finset.range z, (2 * z).choose j := by
    refine Finset.sum_bij (fun k _ => z - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨z - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      rfl
  have htot : ∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j = 4 ^ z := by
    rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hsplit : ∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j =
      2 * (∑ j ∈ Finset.range z, (2 * z).choose j) + (2 * z).choose z := by
    rw [show 2 * z + 1 = z + (z + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ']
    have hsymm : ∑ j ∈ Finset.range z, (2 * z).choose (z + (j + 1)) =
        ∑ j ∈ Finset.range z, (2 * z).choose j := by
      have h1 : ∑ j ∈ Finset.range z, (2 * z).choose (z + (j + 1)) =
          ∑ j ∈ Finset.range z, (2 * z).choose (z - 1 - j) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [Finset.mem_range] at hj
        rw [← Nat.choose_symm (by omega : z + (j + 1) ≤ 2 * z)]
        congr 1
        omega
      rw [h1, Finset.sum_range_reflect]
    rw [hsymm, add_zero]
    ring
  have hnat : 2 * (∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k)) + (2 * z).choose z = 4 ^ z := by
    rw [hS, ← hsplit, htot]
  have hrat : (2 : ℚ) * (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) +
      ((2 * z).choose z : ℚ) = (4 : ℚ) ^ z := by
    exact_mod_cast hnat
  linarith
