import OMAStatements.S_mo_291946

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  have hsum : (∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j) = 4 ^ z := by
    rw [Nat.sum_range_choose, show 2 ^ (2 * z) = 4 ^ z by rw [pow_mul]; norm_num]
  have hsplit : (∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j) =
      (∑ j ∈ Finset.range z, (2 * z).choose j) + (2 * z).choose z +
      (∑ j ∈ Finset.Icc (z + 1) (2 * z), (2 * z).choose j) := by
    rw [show Finset.range (2 * z + 1) =
        (Finset.range z ∪ {z}) ∪ Finset.Icc (z + 1) (2 * z) by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_Icc]; omega,
        Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · rw [Finset.disjoint_singleton_right]; simp
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2
      omega
  have h1 : (∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k)) =
      ∑ j ∈ Finset.range z, (2 * z).choose j := by
    refine Finset.sum_bij (fun k _ => z - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨z - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have h2 : (∑ j ∈ Finset.Icc (z + 1) (2 * z), (2 * z).choose j) =
      ∑ j ∈ Finset.range z, (2 * z).choose j := by
    refine Finset.sum_bij (fun j _ => 2 * z - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Icc] at hj1 hj2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨2 * z - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact (Nat.choose_symm (by omega)).symm
  have hnat : 2 * (∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k)) + (2 * z).choose z = 4 ^ z := by
    omega
  have hrat : (2 : ℚ) * (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) +
      ((2 * z).choose z : ℚ) = 4 ^ z := by
    exact_mod_cast hnat
  linarith
