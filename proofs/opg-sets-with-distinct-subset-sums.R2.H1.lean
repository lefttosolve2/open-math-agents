import OMAReductions.R_opg_sets_with_distinct_subset_sums_R2

theorem OMA.solution : OMA.R_opg_sets_with_distinct_subset_sums_R2.H1 := by
  refine ⟨1, fun n S hS _ hpow => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show S = ∅ by simpa using hS]
  · have hsub : S ⊆ (Finset.range (Nat.log 2 n + 1)).image (2 ^ ·) := fun x hx => by
      obtain ⟨i, rfl⟩ := hpow x hx
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by omega) (Finset.mem_Icc.mp (hS hx)).2)), rfl⟩
    have hcard : (S.card : ℝ) ≤ Nat.log 2 n + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hlog := Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne' : (2 : ℝ) ^ Nat.log 2 n ≤ n)
    rw [Real.log_pow, ← le_div_iff₀ (Real.log_pos (by norm_num))] at hlog
    linarith
