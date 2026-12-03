import OMAStatements.S_arxiv_1803_03469

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hb
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set A := (Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|) with hA
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hnn : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ q (k + 1) - q k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact sub_nonneg.2 (hmono k (k + 1) hk.1 (by omega) (by omega))
  have h1 : ∀ k ∈ A, 1 / Real.sqrt N ≤ q (k + 1) - q k := by
    intro k hk
    rw [hA, Finset.mem_filter] at hk
    rw [abs_of_nonneg (hnn k hk.1)] at hk
    exact hk.2.le
  have h2 := Finset.card_nsmul_le_sum A _ _ h1
  have h3 : ∑ k ∈ A, (q (k + 1) - q k) ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k hk _ => hnn k hk)
  have h4 : ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) = q N - q 1 := by
    have e : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [e, Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub (fun i => q (1 + i)) (N - 1)
    rw [show 1 + (N - 1) = N by omega, add_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [add_assoc]
  have h5 : q N - q 1 ≤ 1 := by
    have := hb N hN le_rfl
    have := hb 1 le_rfl hN
    linarith
  rw [nsmul_eq_mul] at h2
  have h6 : (A.card : ℝ) * (1 / Real.sqrt N) ≤ 1 := by linarith
  apply Nat.le_floor
  rw [mul_one_div, div_le_iff₀ hs, one_mul] at h6
  exact h6
