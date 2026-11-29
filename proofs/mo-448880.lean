import OMAStatements.S_mo_448880

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_448880.main := by
  intro b u hm hb h0 hr
  have hu : ∀ n, 0 < n → 0 ≤ u n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rw [hr n hn]
      refine add_nonneg (hb n) (Finset.sum_nonneg fun k hk => ?_)
      rw [Finset.mem_Ico] at hk
      exact mul_nonneg (ih k hk.2 (by omega)) (hb _)
  have hbu : ∀ n, 0 < n → b n ≤ u n := by
    intro n hn
    rw [hr n hn]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    exact mul_nonneg (hu k (by omega)) (hb _)
  have n1 : ∀ n, 0 ≤ OMA.S_mo_448880.convolution b b n := fun n =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hb _) (hb _)
  have n2 : ∀ n, 0 ≤ OMA.S_mo_448880.convolution u b n := fun n =>
    Finset.sum_nonneg fun k hk => by
      rw [Finset.mem_Ico] at hk
      exact mul_nonneg (hu k (by omega)) (hb _)
  have key : (u - b) =ᶠ[Filter.atTop] OMA.S_mo_448880.convolution u b := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    simp only [Pi.sub_apply]
    rw [hr n hn]; ring
  unfold Asymptotics.IsEquivalent
  rw [Asymptotics.isLittleO_congr key Filter.EventuallyEq.rfl]
  constructor
  · intro h
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) h
    refine Filter.Eventually.of_forall fun n => ?_
    rw [one_mul, Real.norm_of_nonneg (n1 n), Real.norm_of_nonneg (n2 n)]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    exact mul_le_mul_of_nonneg_right (hbu k (by omega)) (hb _)
  · intro h
    have h2 := h.def (show (0:ℝ) < 1/2 by norm_num)
    rw [Filter.eventually_atTop] at h2
    obtain ⟨N, hN⟩ := h2
    have hq : ∀ n ∈ Finset.range (N+1), 0 ≤ u n / b n := by
      intro n _
      refine div_nonneg ?_ (hb n)
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, h0]; norm_num
      · exact hu n h
    obtain ⟨C, hC⟩ : ∃ C, C = 2 + ∑ n ∈ Finset.range (N+1), u n / b n := ⟨_, rfl⟩
    have hC2 : 2 ≤ C := by
      have := Finset.sum_nonneg hq
      linarith
    have hconv : ∀ n, (∀ k, k < n → 0 < k → u k ≤ C * b k) →
        OMA.S_mo_448880.convolution u b n ≤ C * OMA.S_mo_448880.convolution b b n := by
      intro n ih
      unfold OMA.S_mo_448880.convolution
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih k hk.2 (by omega)) (hb _)
    have main : ∀ n, 0 < n → u n ≤ C * b n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases hnN : n ≤ N
        · by_cases hz : b n = 0
          · have : OMA.S_mo_448880.convolution u b n = 0 := by
              refine Finset.sum_eq_zero fun k _ => ?_
              have : b (n-k) = 0 := le_antisymm (hz ▸ hm (Nat.sub_le n k)) (hb _)
              rw [this, mul_zero]
            rw [hr n hn, this, hz]; simp
          · have hpos : 0 < b n := lt_of_le_of_ne (hb n) (Ne.symm hz)
            have := Finset.single_le_sum hq (Finset.mem_range.2 (Nat.lt_succ_of_le hnN))
            have : u n / b n ≤ C := by linarith
            exact (div_le_iff₀ hpos).1 this
        · have h3 := hN n (by omega)
          rw [Real.norm_of_nonneg (n1 n), Real.norm_of_nonneg (hb n)] at h3
          have h4 := hconv n ih
          have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C by linarith)
          have h6 := mul_le_mul_of_nonneg_right hC2 (hb n)
          rw [hr n hn]
          linarith
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound C ?_) h
    refine Filter.Eventually.of_forall fun n => ?_
    rw [Real.norm_of_nonneg (n1 n), Real.norm_of_nonneg (n2 n)]
    exact hconv n fun k _ hk => main k hk
