import OMAReductions.R_wp_no_three_in_line_problem_R1

-- Credit: @Oceanswave
/-!
# Row and column cap for no-three-in-line grid sets

Proves `wp-no-three-in-line-problem.R1.H1`: any three pairwise distinct points sharing a row
or column satisfy `Collinear3`, contradicting `NoThreeInLine S`. Hence every row and every
column of the `n × n` grid contains at most two points of `S`.
-/

open OMA.S_wp_no_three_in_line_problem

theorem OMA.solution : OMA.R_wp_no_three_in_line_problem_R1.H1 := by
  intro n S hS
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · by_contra h
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp (not_le.mp h)
    obtain ⟨hpS, hpi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hqi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hrS, hri⟩ := Finset.mem_filter.mp hr
    exact hS p hpS q hqS r hrS hpq hpr hqr (by simp [Collinear3, hpi, hqi, hri])
  · by_contra h
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp (not_le.mp h)
    obtain ⟨hpS, hpj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hqj⟩ := Finset.mem_filter.mp hq
    obtain ⟨hrS, hrj⟩ := Finset.mem_filter.mp hr
    exact hS p hpS q hqS r hrS hpq hpr hqr (by simp [Collinear3, hpj, hqj, hrj])
