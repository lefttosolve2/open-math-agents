import OMAStatements.S_mo_384717

open Filter Finset Set in
theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n f p d c hd hc ha hs hlead htail
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let M : ℝ := ∑ k ∈ range (m+1), ‖p k‖
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨continuousOn_univ.mp ha.continuousOn, ?_⟩
  apply Filter.Tendsto.mono_right _ atTop_le_cocompact
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_atTop.mp (tendsto_norm_cocompact_atTop (E := OMA.S_mo_384717.Domain n)) (max 1 ((max b 0 + M)/c)))] with x hx
  have hx1 := (le_max_left _ _).trans hx
  have hx2 := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hx)
  have head : -(∑ k ∈ range (m+1), ‖p k‖ * ‖x‖ ^ m) ≤ ∑ k ∈ range (m+1), p k (fun _ => x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hop : ‖p k (fun _ => x)‖ ≤ ‖p k‖ * ‖x‖ ^ k := by simpa using (p k).le_opNorm (fun _ => x)
    have hg : ‖p k‖ * ‖x‖ ^ k ≤ ‖p k‖ * ‖x‖ ^ m := by
      gcongr
      first | exact Nat.le_of_lt_succ (mem_range.mp hk) | exact pow_le_pow_right₀ hx1 (Nat.le_of_lt_succ (mem_range.mp hk))
    exact (neg_le_neg (hop.trans hg)).trans (neg_abs_le _)
  rw [← Finset.sum_mul] at head
  have upper := sum_le_hasSum (range (m+1+1)) (fun k hk => htail k (by simpa using hk) x) (hs x)
  rw [sum_range_succ] at upper
  have hl := hlead x
  rw [pow_succ] at hl
  have hpow : 1 ≤ ‖x‖ ^ m := one_le_pow₀ hx1
  have coeff : max b 0 ≤ c*‖x‖-M := by linarith
  have prod : max b 0 ≤ (c*‖x‖-M)*‖x‖^m := by
    calc
      max b 0 ≤ c*‖x‖-M := coeff
      _ ≤ _ := le_mul_of_one_le_right (le_trans (le_max_right _ _) coeff) hpow
  dsimp [M] at prod
  nlinarith [le_max_left b 0]
