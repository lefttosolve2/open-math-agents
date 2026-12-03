import OMAStatements.S_arxiv_2310_15359

theorem OMA.X_arxiv_2310_15359.key (ν : ℝ) (hν : 0 < ν) (a c : ℝ) :
    HasDerivAt (fun t => OMA.S_arxiv_2310_15359.smoothAbs ν (a + c * t))
      (c * OMA.S_arxiv_2310_15359.smoothSlope ν a) 0 := by
  unfold OMA.S_arxiv_2310_15359.smoothSlope OMA.S_arxiv_2310_15359.smoothAbs
  have h1 : HasDerivAt (fun t : ℝ => (a + c * t) ^ 2 + ν ^ 2) (2 * (a + c * 0) * c) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul c).const_add a).pow 2
    exact (this.add_const (ν ^ 2)).congr_deriv (by simp)
  have hpos : (a + c * 0) ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h2 := h1.sqrt hpos
  refine h2.congr_deriv ?_
  have hs : 0 < Real.sqrt (a ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr (by positivity)
  simp only [mul_zero, add_zero]
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  classical
  unfold OMA.S_arxiv_2310_15359.totalVariation
  set δ : R → ℕ → ℝ := fun r j => if r = r₀ ∧ j = k then 1 else 0 with hδ
  set s : R → ℕ → ℝ := fun r j => OMA.S_arxiv_2310_15359.smoothSlope ν (u r (j + 1) - u r j) with hs
  have hfun : (fun t => ∑ r, ∑ j ∈ Finset.range n, OMA.S_arxiv_2310_15359.smoothAbs ν
      ((u r (j + 1) + if r = r₀ ∧ j + 1 = k then t else 0) - (u r j + if r = r₀ ∧ j = k then t else 0))) =
      fun t => ∑ r, ∑ j ∈ Finset.range n, OMA.S_arxiv_2310_15359.smoothAbs ν
        ((u r (j + 1) - u r j) + (δ r (j + 1) - δ r j) * t) := by
    funext t
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [hδ]
    split_ifs <;> ring
  rw [hfun]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => HasDerivAt.fun_sum (u := Finset.range n)
    (fun j _ => OMA.X_arxiv_2310_15359.key ν hν (u r (j + 1) - u r j) (δ r (j + 1) - δ r j)))
  refine hd.congr_deriv ?_
  have hA : ∑ r, ∑ j ∈ Finset.range n, δ r (j + 1) * s r j = if 0 < k then s r₀ (k - 1) else 0 := by
    rw [Finset.sum_eq_single r₀]
    · by_cases hk0 : 0 < k
      · rw [if_pos hk0, Finset.sum_eq_single (k - 1)]
        · simp [hδ, Nat.sub_add_cancel hk0]
        · intro j _ hj
          simp only [hδ]
          rw [if_neg (by omega), zero_mul]
        · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
      · rw [if_neg hk0]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [hδ]
        rw [if_neg (by omega), zero_mul]
    · intro r _ hr
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [hδ]
      rw [if_neg (by tauto), zero_mul]
    · simp
  have hB : ∑ r, ∑ j ∈ Finset.range n, δ r j * s r j = if k < n then s r₀ k else 0 := by
    rw [Finset.sum_eq_single r₀]
    · by_cases hkn : k < n
      · rw [if_pos hkn, Finset.sum_eq_single k]
        · simp [hδ]
        · intro j _ hj
          simp only [hδ]
          rw [if_neg (by omega), zero_mul]
        · intro h; exfalso; apply h; rw [Finset.mem_range]; exact hkn
      · rw [if_neg hkn]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp only [hδ]
        rw [if_neg (by omega), zero_mul]
    · intro r _ hr
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [hδ]
      rw [if_neg (by tauto), zero_mul]
    · simp
  have hsplit : ∑ r, ∑ j ∈ Finset.range n, (δ r (j + 1) - δ r j) * s r j =
      (∑ r, ∑ j ∈ Finset.range n, δ r (j + 1) * s r j) - ∑ r, ∑ j ∈ Finset.range n, δ r j * s r j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, hA, hB]
  have hk1 : 0 < k → k - 1 + 1 = k := fun h => Nat.sub_add_cancel h
  by_cases hk0 : 0 < k
  · rw [if_pos hk0, if_pos hk0]; simp only [hs, hk1 hk0]
  · rw [if_neg hk0, if_neg hk0]
