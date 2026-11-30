import OMAReductions.R_wp_no_three_in_line_problem_R1

-- Step wp-no-three-in-line-problem.R1.H1: hypothesis H1 of reduction wp-no-three-in-line-problem.R1
-- Credit: @benfavre
-- H1 := ∀ n : ℕ, ∀ S : Finset (Fin n × Fin n), NoThreeInLine S →     (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card ≤ 2) ∧     (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card ≤ 2)

theorem OMA.solution : OMA.R_wp_no_three_in_line_problem_R1.H1 := by
  intro n S hS
  constructor
  · intro i
    by_contra h
    push_neg at h
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp h
    simp only [Finset.mem_filter] at hp hq hr
    apply hS p hp.1 q hq.1 r hr.1 hpq hpr hqr
    unfold OMA.S_wp_no_three_in_line_problem.Collinear3
    rw [hp.2, hq.2, hr.2]
    ring
  · intro j
    by_contra h
    push_neg at h
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp h
    simp only [Finset.mem_filter] at hp hq hr
    apply hS p hp.1 q hq.1 r hr.1 hpq hpr hqr
    unfold OMA.S_wp_no_three_in_line_problem.Collinear3
    rw [hp.2, hq.2, hr.2]
    ring
