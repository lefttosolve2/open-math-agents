import OMAStatements.S_mo_124111

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- Degree 1: p(1) - p(-1) = 2. Degree 2: p(1) + p(-1) - 2 p(0) = 2.
-- Degree 3: p(1) - 2 p(1/2) + 2 p(-1/2) - p(-1) = 3/2. In each case one of the values is large.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hp hdeg
  have hlead : p.coeff n = 1 := by rw [← hdeg]; exact hp.coeff_natDegree
  have hev : ∀ x : ℝ, p.eval x = ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i := by
    intro x; rw [eval_eq_sum_range, hdeg]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  by_contra h
  push Not at h
  rcases hn with rfl | rfl | rfl
  · have h1 := h 1 (by norm_num)
    have h2 := h (-1) (by norm_num)
    rw [hev] at h1 h2
    simp [Finset.sum_range_succ, hlead] at h1 h2
    rw [abs_lt] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := h 1 (by norm_num)
    have h2 := h (-1) (by norm_num)
    have h3 := h 0 (by norm_num)
    rw [hev] at h1 h2 h3
    simp [Finset.sum_range_succ, hlead] at h1 h2 h3
    rw [abs_lt] at h1 h2 h3
    norm_num at h1 h2 h3
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · have h1 := h 1 (by norm_num)
    have h2 := h (-1) (by norm_num)
    have h3 := h (1 / 2) (by norm_num)
    have h4 := h (-1 / 2) (by norm_num)
    rw [hev] at h1 h2 h3 h4
    simp [Finset.sum_range_succ, hlead] at h1 h2 h3 h4
    rw [abs_lt] at h1 h2 h3 h4
    norm_num at h1 h2 h3 h4
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
