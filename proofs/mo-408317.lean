import OMAStatements.S_mo_408317

open OMA.S_mo_408317

lemma mo408317_Qnonneg (r : ℚ) (hr : 0 < r) : 0 ≤ Q r := by
  unfold Q
  split_ifs with h
  · exact le_refl _
  · apply one_div_nonneg.mpr
    rw [sub_nonneg]
    push_cast
    have ha : (0 : ℝ) < (r.num : ℝ) := by exact_mod_cast Rat.num_pos.mpr hr
    have hb : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.den_pos
    by_cases h0 : |(r.num : ℝ) - (r.den : ℝ)| = 0
    · rw [h0, Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))
        (abs_le.mpr ⟨by linarith, by linarith⟩)

lemma mo408317_Qbound (N : ℝ) (hN : 1 < N) (r : ℚ) (h1 : 1 ≤ r) (h2 : (r : ℝ) ≤ 1 + 1 / N) :
    Q r ≤ 1 / Real.log N := by
  unfold Q
  split_ifs with h
  · exact one_div_nonneg.mpr (Real.log_nonneg hN.le)
  · have hr : 1 < r := lt_of_le_of_ne h1 (Ne.symm h)
    have hb : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
    have hab : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    have hr' : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hN0 : (0 : ℝ) < N := by linarith
    have hgt : (r.den : ℝ) < (r.num : ℝ) := by
      rw [hab, lt_div_iff₀ hb] at hr'
      linarith
    have h3 : (r.num : ℝ) ≤ (r.den : ℝ) + (r.den : ℝ) / N := by
      rw [hab, div_le_iff₀ hb] at h2
      have e : (1 + 1 / N) * (r.den : ℝ) = (r.den : ℝ) + (r.den : ℝ) / N := by ring
      linarith
    have h4 : ((r.num : ℝ) - (r.den : ℝ)) * N ≤ (r.den : ℝ) := by
      rw [← le_div_iff₀ hN0]
      linarith
    have hd : (0 : ℝ) < (r.num : ℝ) - (r.den : ℝ) := sub_pos.2 hgt
    push_cast
    rw [abs_of_pos hd, ← Real.log_div (by linarith) (ne_of_gt hd)]
    apply one_div_le_one_div_of_le (Real.log_pos hN)
    apply Real.log_le_log hN0
    rw [le_div_iff₀ hd]
    linarith

lemma mo408317_exists_t (q : ℚ) : ∀ m : ℕ, 2 < q ^ m → ∃ t : ℕ, q ^ t ≤ 2 ∧ 2 < q ^ (t + 1) := by
  intro m
  induction m with
  | zero => intro h; norm_num at h
  | succ k ih =>
    intro h
    by_cases hk : 2 < q ^ k
    · exact ih hk
    · exact ⟨k, not_lt.mp hk, h⟩

lemma mo408317_C2 (n : ℕ) (hn : 2 ≤ n) : C 2 ≤ 2 / Real.log (n : ℝ) := by
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℚ) < 1 + 1 / (n : ℚ) := by
    have : (0 : ℚ) < 1 / (n : ℚ) := by positivity
    linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℚ) hr1
  obtain ⟨t, ht1, ht2⟩ := mo408317_exists_t _ m hm
  have hpos : (0 : ℚ) < (1 + 1 / (n : ℚ)) ^ t := by positivity
  have hr2a : (1 : ℚ) ≤ 2 / (1 + 1 / (n : ℚ)) ^ t := by
    rw [le_div_iff₀ hpos]; linarith
  have hr2b : 2 / (1 + 1 / (n : ℚ)) ^ t ≤ 1 + 1 / (n : ℚ) := by
    rw [div_le_iff₀ hpos, ← pow_succ']; exact ht2.le
  have hc1 : (((1 + 1 / (n : ℚ) : ℚ)) : ℝ) ≤ 1 + 1 / (n : ℝ) := by push_cast; exact le_refl _
  have hc2 : (((2 / (1 + 1 / (n : ℚ)) ^ t : ℚ)) : ℝ) ≤ 1 + 1 / (n : ℝ) := by
    have : (((2 / (1 + 1 / (n : ℚ)) ^ t : ℚ)) : ℝ) ≤ (((1 + 1 / (n : ℚ) : ℚ)) : ℝ) := by
      exact_mod_cast hr2b
    exact this.trans hc1
  have hQ1 := mo408317_Qbound (n : ℝ) (by linarith) _ hr1.le hc1
  have hQ2 := mo408317_Qbound (n : ℝ) (by linarith) _ hr2a hc2
  have hmem : Q (1 + 1 / (n : ℚ)) + Q (2 / (1 + 1 / (n : ℚ)) ^ t) ∈
      {s : ℝ | ∃ l : List (ℚ × ℕ), (∀ x ∈ l, 0 < x.1) ∧
        (l.map (fun x => x.1 ^ x.2)).prod = 2 ∧ s = (l.map (fun x => Q x.1)).sum} := by
    refine ⟨[(1 + 1 / (n : ℚ), t), (2 / (1 + 1 / (n : ℚ)) ^ t, 1)], ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact lt_trans zero_lt_one hr1
      · exact lt_of_lt_of_le zero_lt_one hr2a
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one]
      field_simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hbdd : BddBelow {s : ℝ | ∃ l : List (ℚ × ℕ), (∀ x ∈ l, 0 < x.1) ∧
        (l.map (fun x => x.1 ^ x.2)).prod = 2 ∧ s = (l.map (fun x => Q x.1)).sum} := by
    refine ⟨0, ?_⟩
    rintro s ⟨l, hl, -, rfl⟩
    apply List.sum_nonneg
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact mo408317_Qnonneg _ (hl x hx)
  have := csInf_le hbdd hmem
  have e : 2 / Real.log (n : ℝ) = 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) := by ring
  unfold C
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408317.main) := by
  intro h
  have hc : 0 < C 2 := h.1 2 (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (Real.exp (2 / C 2)))
  have hn2 : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hne : Real.exp (2 / C 2) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hn2' : 2 ≤ n := by
    have : (2 : ℕ) < n := by exact_mod_cast hn2
    exact this.le
  have hlog : 2 / C 2 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt (by linarith)).mpr hne
  have hlogpos : 0 < Real.log (n : ℝ) := lt_trans (by positivity) hlog
  have hb := mo408317_C2 n hn2'
  rw [div_lt_iff₀ hc] at hlog
  rw [le_div_iff₀ hlogpos] at hb
  linarith [mul_comm (C 2) (Real.log (n : ℝ))]
