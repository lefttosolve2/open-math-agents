import OMAStatements.S_arxiv_2405_12013

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12013.main := by
  intro n c₁ c₂ d _ _ hc₁ hd hsq k _ hkn
  have hhead : (∑ i ∈ Finset.range k, d i) ≤ (k : ℤ) * c₁ := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, c₁ := by
        apply Finset.sum_le_sum
        intro i hi
        exact (hd i ((Finset.mem_range.mp hi).trans_le hkn)).2
      _ = _ := by simp
  have htail : ((n : ℤ) - (k : ℤ)) * min c₂ (k : ℤ) ≤
      ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ) := by
    rw [← Nat.cast_sub hkn]
    calc
      _ = ∑ i ∈ Finset.range (n - k), min c₂ (k : ℤ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact min_le_min (hd (k + i) (by omega)).1 le_rfl
  have hkey : (k : ℤ) * c₁ ≤ (k : ℤ) * ((k : ℤ) - 1) +
      ((n : ℤ) - (k : ℤ)) * min c₂ (k : ℤ) := by
    by_cases h : (k : ℤ) ≤ c₂
    · rw [min_eq_right h]
      have hlin : c₁ ≤ (n : ℤ) - 1 := by omega
      calc
        _ ≤ (k : ℤ) * ((n : ℤ) - 1) := mul_le_mul_of_nonneg_left hlin (by positivity)
        _ = _ := by ring
    · rw [min_eq_left (le_of_not_ge h)]
      nlinarith [sq_nonneg (2 * (k : ℤ) - (c₁ + c₂ + 1))]
  linarith
