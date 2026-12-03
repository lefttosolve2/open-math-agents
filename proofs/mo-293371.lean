import OMAStatements.S_mo_293371

open OMA.S_mo_293371 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2' : 1.4 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5a : (2.2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5b : Real.sqrt 5 < 2.3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have step : ∀ y : ℝ, Real.sqrt 2 ≤ y → Real.sqrt 2 ≤ f y := by
    intro y hy
    unfold f
    split_ifs with h
    · exact Real.sqrt_le_sqrt h
    · push_neg at h
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg 2)]
  have x1 : Real.sqrt 2 ≤ x 1 := by
    simp only [x, Function.iterate_one]
    unfold f
    rw [if_neg (by linarith)]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hs2.le (by linarith : (0 : ℝ) ≤ 2 - (1 + Real.sqrt 5) / 2)]
  have hall : ∀ n, 1 ≤ n → Real.sqrt 2 ≤ x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact x1
    | succ n hn ih =>
      simp only [x] at ih ⊢
      rw [Function.iterate_succ_apply']
      exact step _ ih
  refine ⟨hall, ?_, ?_⟩
  · have := hall 11 (by norm_num)
    linarith [Real.sqrt_nonneg 2]
  · intro ht
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < Real.sqrt 2 by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have h1 := hN (N + 1) (by omega)
    have h2 := hall (N + 1) (by omega)
    linarith
