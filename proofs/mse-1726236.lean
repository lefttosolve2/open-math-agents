import OMAStatements.S_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have pos : ∀ n, 0 < OMA.S_mse_1726236.product n := by
    intro n
    unfold OMA.S_mse_1726236.product
    apply Finset.prod_pos
    intro p _
    split_ifs with hp
    · have : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
      have : 0 < 1 - 1 / (p:ℚ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    · norm_num
  refine ⟨pos, ?_, ?_⟩
  · intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    have hm : (1:ℚ) ≤ m := by have := hp.two_le; exact_mod_cast (by omega : 1 ≤ m)
    have hP := pos m
    simp only [Nat.add_sub_cancel]
    unfold OMA.S_mse_1726236.product at *
    rw [Finset.prod_range_succ _ (m + 1), if_pos hp]
    push_cast
    set P := ∏ x ∈ Finset.range (m + 1), if Nat.Prime x then (1 - 1 / (x:ℚ))⁻¹ else 1
    have hm0 : (m:ℚ) ≠ 0 := by linarith
    have hm1 : (m:ℚ) + 1 ≠ 0 := by linarith
    have : (1 - 1 / ((m:ℚ) + 1)) = m / (m + 1) := by field_simp; ring
    rw [this, inv_div]
    field_simp
    ring_nf; exact (mul_inv_cancel₀ hm0).symm
  · intro n hn hnp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    unfold OMA.S_mse_1726236.product
    rw [Finset.prod_range_succ _ (m + 1), if_neg hnp, mul_one]
