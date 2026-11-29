import OMAStatements.S_mo_124111

-- Credit: @Oceanswave
/-! Direct proof of `mo-124111`: evaluates a monic real polynomial of degree `1`, `2`, or `3`
at the Chebyshev extrema `{±1}`, `{±1, 0}`, or `{±1, ±1/2}` and bounds the alternating sum. -/

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hp hd
  have hc : p.coeff n = 1 := by rw [← hd, Polynomial.coeff_natDegree]; exact hp
  have hev : ∀ x : ℝ, p.eval x = ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i := fun x => by
    rw [Polynomial.eval_eq_sum_range, hd]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · by_contra! h
    have h1 := abs_lt.mp (h 1 ⟨by norm_num, by norm_num⟩)
    have h2 := abs_lt.mp (h (-1) ⟨by norm_num, by norm_num⟩)
    norm_num at h1 h2
    have hsum : p.eval 1 - p.eval (-1) = 2 := by
      simp only [hev, Finset.sum_range_succ, Finset.sum_range_zero, hc]; ring
    linarith
  · by_contra! h
    have h1 := abs_lt.mp (h 1 ⟨by norm_num, by norm_num⟩)
    have h2 := abs_lt.mp (h 0 ⟨by norm_num, by norm_num⟩)
    have h3 := abs_lt.mp (h (-1) ⟨by norm_num, by norm_num⟩)
    norm_num at h1 h2 h3
    have hsum : p.eval 1 - 2 * p.eval 0 + p.eval (-1) = 2 := by
      simp only [hev, Finset.sum_range_succ, Finset.sum_range_zero, hc]; ring
    linarith
  · by_contra! h
    have h1 := abs_lt.mp (h 1 ⟨by norm_num, by norm_num⟩)
    have h2 := abs_lt.mp (h (1 / 2) ⟨by norm_num, by norm_num⟩)
    have h3 := abs_lt.mp (h (-1 / 2) ⟨by norm_num, by norm_num⟩)
    have h4 := abs_lt.mp (h (-1) ⟨by norm_num, by norm_num⟩)
    norm_num at h1 h2 h3 h4
    have hsum : p.eval 1 - 2 * p.eval (1 / 2) + 2 * p.eval (-1 / 2) - p.eval (-1) = 3 / 2 := by
      simp only [hev, Finset.sum_range_succ, Finset.sum_range_zero, hc]; ring
    linarith
