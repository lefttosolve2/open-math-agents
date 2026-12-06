import OMAReductions.R_oeis_a343564_R1

-- Step oeis-a343564.R1.H1: hypothesis H1 of reduction oeis-a343564.R1
-- Credit: @dreadloop
-- H1 := forall 1 <= n <= 120, a n <= n iff n is one of 1, 2, 3, 5, 7, 11, 19, 31.
-- Eight values are computed exactly; the rest are shown with a short partial sum of a n
-- that already exceeds n.

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  intro n hn h1
  interval_cases n
  · have hv : OMA.S_oeis_a343564.a 1 = 0 := by decide
    rw [hv]
    decide
  · have hv : OMA.S_oeis_a343564.a 2 = 0 := by decide
    rw [hv]
    decide
  · have hv : OMA.S_oeis_a343564.a 3 = 0 := by decide
    rw [hv]
    decide
  · have hsub : ({5, 3} : Finset ℕ) ⊆ (Finset.range 8).filter (fun p => p.Prime ∧ (8 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({5, 3} : Finset ℕ), 8 % p ≤ OMA.S_oeis_a343564.a 4 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({5, 3} : Finset ℕ), 8 % p = 5 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (4 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 4 < OMA.S_oeis_a343564.a 4 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hv : OMA.S_oeis_a343564.a 5 = 4 := by decide
    rw [hv]
    decide
  · have hsub : ({7, 5} : Finset ℕ) ⊆ (Finset.range 12).filter (fun p => p.Prime ∧ (12 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({7, 5} : Finset ℕ), 12 % p ≤ OMA.S_oeis_a343564.a 6 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({7, 5} : Finset ℕ), 12 % p = 7 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (6 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 6 < OMA.S_oeis_a343564.a 6 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hv : OMA.S_oeis_a343564.a 7 = 5 := by decide
    rw [hv]
    decide
  · have hsub : ({11, 13, 5} : Finset ℕ) ⊆ (Finset.range 16).filter (fun p => p.Prime ∧ (16 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({11, 13, 5} : Finset ℕ), 16 % p ≤ OMA.S_oeis_a343564.a 8 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({11, 13, 5} : Finset ℕ), 16 % p = 9 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (8 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 8 < OMA.S_oeis_a343564.a 8 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({11, 13} : Finset ℕ) ⊆ (Finset.range 18).filter (fun p => p.Prime ∧ (18 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({11, 13} : Finset ℕ), 18 % p ≤ OMA.S_oeis_a343564.a 9 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({11, 13} : Finset ℕ), 18 % p = 12 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (9 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 9 < OMA.S_oeis_a343564.a 9 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({13, 7} : Finset ℕ) ⊆ (Finset.range 20).filter (fun p => p.Prime ∧ (20 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({13, 7} : Finset ℕ), 20 % p ≤ OMA.S_oeis_a343564.a 10 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({13, 7} : Finset ℕ), 20 % p = 13 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (10 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 10 < OMA.S_oeis_a343564.a 10 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hv : OMA.S_oeis_a343564.a 11 = 11 := by decide
    rw [hv]
    decide
  · have hsub : ({13, 17} : Finset ℕ) ⊆ (Finset.range 24).filter (fun p => p.Prime ∧ (24 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({13, 17} : Finset ℕ), 24 % p ≤ OMA.S_oeis_a343564.a 12 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({13, 17} : Finset ℕ), 24 % p = 18 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (12 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 12 < OMA.S_oeis_a343564.a 12 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({19, 7, 23} : Finset ℕ) ⊆ (Finset.range 26).filter (fun p => p.Prime ∧ (26 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({19, 7, 23} : Finset ℕ), 26 % p ≤ OMA.S_oeis_a343564.a 13 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({19, 7, 23} : Finset ℕ), 26 % p = 15 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (13 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 13 < OMA.S_oeis_a343564.a 13 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({17, 11} : Finset ℕ) ⊆ (Finset.range 28).filter (fun p => p.Prime ∧ (28 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({17, 11} : Finset ℕ), 28 % p ≤ OMA.S_oeis_a343564.a 14 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({17, 11} : Finset ℕ), 28 % p = 17 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (14 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 14 < OMA.S_oeis_a343564.a 14 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({17, 19} : Finset ℕ) ⊆ (Finset.range 30).filter (fun p => p.Prime ∧ (30 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({17, 19} : Finset ℕ), 30 % p ≤ OMA.S_oeis_a343564.a 15 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({17, 19} : Finset ℕ), 30 % p = 24 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (15 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 15 < OMA.S_oeis_a343564.a 15 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({19, 13} : Finset ℕ) ⊆ (Finset.range 32).filter (fun p => p.Prime ∧ (32 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({19, 13} : Finset ℕ), 32 % p ≤ OMA.S_oeis_a343564.a 16 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({19, 13} : Finset ℕ), 32 % p = 19 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (16 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 16 < OMA.S_oeis_a343564.a 16 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({23, 29, 5} : Finset ℕ) ⊆ (Finset.range 34).filter (fun p => p.Prime ∧ (34 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({23, 29, 5} : Finset ℕ), 34 % p ≤ OMA.S_oeis_a343564.a 17 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({23, 29, 5} : Finset ℕ), 34 % p = 20 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (17 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 17 < OMA.S_oeis_a343564.a 17 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({19, 23} : Finset ℕ) ⊆ (Finset.range 36).filter (fun p => p.Prime ∧ (36 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({19, 23} : Finset ℕ), 36 % p ≤ OMA.S_oeis_a343564.a 18 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({19, 23} : Finset ℕ), 36 % p = 30 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (18 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 18 < OMA.S_oeis_a343564.a 18 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hv : OMA.S_oeis_a343564.a 19 = 10 := by decide
    rw [hv]
    decide
  · have hsub : ({23, 29} : Finset ℕ) ⊆ (Finset.range 40).filter (fun p => p.Prime ∧ (40 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({23, 29} : Finset ℕ), 40 % p ≤ OMA.S_oeis_a343564.a 20 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({23, 29} : Finset ℕ), 40 % p = 28 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (20 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 20 < OMA.S_oeis_a343564.a 20 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({23, 29} : Finset ℕ) ⊆ (Finset.range 42).filter (fun p => p.Prime ∧ (42 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({23, 29} : Finset ℕ), 42 % p ≤ OMA.S_oeis_a343564.a 21 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({23, 29} : Finset ℕ), 42 % p = 32 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (21 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 21 < OMA.S_oeis_a343564.a 21 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({31, 37, 13} : Finset ℕ) ⊆ (Finset.range 44).filter (fun p => p.Prime ∧ (44 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({31, 37, 13} : Finset ℕ), 44 % p ≤ OMA.S_oeis_a343564.a 22 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({31, 37, 13} : Finset ℕ), 44 % p = 25 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (22 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 22 < OMA.S_oeis_a343564.a 22 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({29, 17} : Finset ℕ) ⊆ (Finset.range 46).filter (fun p => p.Prime ∧ (46 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({29, 17} : Finset ℕ), 46 % p ≤ OMA.S_oeis_a343564.a 23 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({29, 17} : Finset ℕ), 46 % p = 29 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (23 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 23 < OMA.S_oeis_a343564.a 23 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({29, 31} : Finset ℕ) ⊆ (Finset.range 48).filter (fun p => p.Prime ∧ (48 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({29, 31} : Finset ℕ), 48 % p ≤ OMA.S_oeis_a343564.a 24 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({29, 31} : Finset ℕ), 48 % p = 36 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (24 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 24 < OMA.S_oeis_a343564.a 24 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({31, 37} : Finset ℕ) ⊆ (Finset.range 50).filter (fun p => p.Prime ∧ (50 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({31, 37} : Finset ℕ), 50 % p ≤ OMA.S_oeis_a343564.a 25 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({31, 37} : Finset ℕ), 50 % p = 32 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (25 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 25 < OMA.S_oeis_a343564.a 25 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({29, 41} : Finset ℕ) ⊆ (Finset.range 52).filter (fun p => p.Prime ∧ (52 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({29, 41} : Finset ℕ), 52 % p ≤ OMA.S_oeis_a343564.a 26 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({29, 41} : Finset ℕ), 52 % p = 34 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (26 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 26 < OMA.S_oeis_a343564.a 26 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({31, 37} : Finset ℕ) ⊆ (Finset.range 54).filter (fun p => p.Prime ∧ (54 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({31, 37} : Finset ℕ), 54 % p ≤ OMA.S_oeis_a343564.a 27 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({31, 37} : Finset ℕ), 54 % p = 40 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (27 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 27 < OMA.S_oeis_a343564.a 27 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({37, 19} : Finset ℕ) ⊆ (Finset.range 56).filter (fun p => p.Prime ∧ (56 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({37, 19} : Finset ℕ), 56 % p ≤ OMA.S_oeis_a343564.a 28 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({37, 19} : Finset ℕ), 56 % p = 37 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (28 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 28 < OMA.S_oeis_a343564.a 28 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({41, 47, 17} : Finset ℕ) ⊆ (Finset.range 58).filter (fun p => p.Prime ∧ (58 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({41, 47, 17} : Finset ℕ), 58 % p ≤ OMA.S_oeis_a343564.a 29 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({41, 47, 17} : Finset ℕ), 58 % p = 35 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (29 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 29 < OMA.S_oeis_a343564.a 29 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({31, 37} : Finset ℕ) ⊆ (Finset.range 60).filter (fun p => p.Prime ∧ (60 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({31, 37} : Finset ℕ), 60 % p ≤ OMA.S_oeis_a343564.a 30 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({31, 37} : Finset ℕ), 60 % p = 52 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (30 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 30 < OMA.S_oeis_a343564.a 30 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hv : OMA.S_oeis_a343564.a 31 = 29 := by decide
    rw [hv]
    decide
  · have hsub : ({41, 23} : Finset ℕ) ⊆ (Finset.range 64).filter (fun p => p.Prime ∧ (64 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({41, 23} : Finset ℕ), 64 % p ≤ OMA.S_oeis_a343564.a 32 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({41, 23} : Finset ℕ), 64 % p = 41 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (32 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 32 < OMA.S_oeis_a343564.a 32 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({37, 43} : Finset ℕ) ⊆ (Finset.range 66).filter (fun p => p.Prime ∧ (66 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({37, 43} : Finset ℕ), 66 % p ≤ OMA.S_oeis_a343564.a 33 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({37, 43} : Finset ℕ), 66 % p = 52 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (33 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 33 < OMA.S_oeis_a343564.a 33 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({37, 61} : Finset ℕ) ⊆ (Finset.range 68).filter (fun p => p.Prime ∧ (68 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({37, 61} : Finset ℕ), 68 % p ≤ OMA.S_oeis_a343564.a 34 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({37, 61} : Finset ℕ), 68 % p = 38 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (34 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 34 < OMA.S_oeis_a343564.a 34 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({41, 47} : Finset ℕ) ⊆ (Finset.range 70).filter (fun p => p.Prime ∧ (70 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({41, 47} : Finset ℕ), 70 % p ≤ OMA.S_oeis_a343564.a 35 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({41, 47} : Finset ℕ), 70 % p = 52 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (35 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 35 < OMA.S_oeis_a343564.a 35 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({41, 43} : Finset ℕ) ⊆ (Finset.range 72).filter (fun p => p.Prime ∧ (72 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({41, 43} : Finset ℕ), 72 % p ≤ OMA.S_oeis_a343564.a 36 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({41, 43} : Finset ℕ), 72 % p = 60 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (36 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 36 < OMA.S_oeis_a343564.a 36 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({43, 61} : Finset ℕ) ⊆ (Finset.range 74).filter (fun p => p.Prime ∧ (74 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({43, 61} : Finset ℕ), 74 % p ≤ OMA.S_oeis_a343564.a 37 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({43, 61} : Finset ℕ), 74 % p = 44 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (37 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 37 < OMA.S_oeis_a343564.a 37 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({47, 53} : Finset ℕ) ⊆ (Finset.range 76).filter (fun p => p.Prime ∧ (76 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({47, 53} : Finset ℕ), 76 % p ≤ OMA.S_oeis_a343564.a 38 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({47, 53} : Finset ℕ), 76 % p = 52 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (38 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 38 < OMA.S_oeis_a343564.a 38 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({41, 47} : Finset ℕ) ⊆ (Finset.range 78).filter (fun p => p.Prime ∧ (78 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({41, 47} : Finset ℕ), 78 % p ≤ OMA.S_oeis_a343564.a 39 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({41, 47} : Finset ℕ), 78 % p = 68 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (39 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 39 < OMA.S_oeis_a343564.a 39 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({43, 61} : Finset ℕ) ⊆ (Finset.range 80).filter (fun p => p.Prime ∧ (80 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({43, 61} : Finset ℕ), 80 % p ≤ OMA.S_oeis_a343564.a 40 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({43, 61} : Finset ℕ), 80 % p = 56 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (40 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 40 < OMA.S_oeis_a343564.a 40 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({53, 29} : Finset ℕ) ⊆ (Finset.range 82).filter (fun p => p.Prime ∧ (82 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({53, 29} : Finset ℕ), 82 % p ≤ OMA.S_oeis_a343564.a 41 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({53, 29} : Finset ℕ), 82 % p = 53 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (41 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 41 < OMA.S_oeis_a343564.a 41 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({43, 47} : Finset ℕ) ⊆ (Finset.range 84).filter (fun p => p.Prime ∧ (84 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({43, 47} : Finset ℕ), 84 % p ≤ OMA.S_oeis_a343564.a 42 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({43, 47} : Finset ℕ), 84 % p = 78 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (42 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 42 < OMA.S_oeis_a343564.a 42 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({67, 73, 19, 13} : Finset ℕ) ⊆ (Finset.range 86).filter (fun p => p.Prime ∧ (86 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({67, 73, 19, 13} : Finset ℕ), 86 % p ≤ OMA.S_oeis_a343564.a 43 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({67, 73, 19, 13} : Finset ℕ), 86 % p = 50 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (43 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 43 < OMA.S_oeis_a343564.a 43 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({47, 59} : Finset ℕ) ⊆ (Finset.range 88).filter (fun p => p.Prime ∧ (88 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({47, 59} : Finset ℕ), 88 % p ≤ OMA.S_oeis_a343564.a 44 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({47, 59} : Finset ℕ), 88 % p = 70 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (44 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 44 < OMA.S_oeis_a343564.a 44 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({47, 53} : Finset ℕ) ⊆ (Finset.range 90).filter (fun p => p.Prime ∧ (90 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({47, 53} : Finset ℕ), 90 % p ≤ OMA.S_oeis_a343564.a 45 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({47, 53} : Finset ℕ), 90 % p = 80 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (45 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 45 < OMA.S_oeis_a343564.a 45 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({61, 31} : Finset ℕ) ⊆ (Finset.range 92).filter (fun p => p.Prime ∧ (92 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({61, 31} : Finset ℕ), 92 % p ≤ OMA.S_oeis_a343564.a 46 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({61, 31} : Finset ℕ), 92 % p = 61 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (46 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 46 < OMA.S_oeis_a343564.a 46 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({53, 71} : Finset ℕ) ⊆ (Finset.range 94).filter (fun p => p.Prime ∧ (94 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({53, 71} : Finset ℕ), 94 % p ≤ OMA.S_oeis_a343564.a 47 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({53, 71} : Finset ℕ), 94 % p = 64 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (47 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 47 < OMA.S_oeis_a343564.a 47 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({53, 59} : Finset ℕ) ⊆ (Finset.range 96).filter (fun p => p.Prime ∧ (96 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({53, 59} : Finset ℕ), 96 % p ≤ OMA.S_oeis_a343564.a 48 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({53, 59} : Finset ℕ), 96 % p = 80 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (48 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 48 < OMA.S_oeis_a343564.a 48 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({61, 67} : Finset ℕ) ⊆ (Finset.range 98).filter (fun p => p.Prime ∧ (98 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({61, 67} : Finset ℕ), 98 % p ≤ OMA.S_oeis_a343564.a 49 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({61, 67} : Finset ℕ), 98 % p = 68 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (49 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 49 < OMA.S_oeis_a343564.a 49 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({53, 59} : Finset ℕ) ⊆ (Finset.range 100).filter (fun p => p.Prime ∧ (100 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({53, 59} : Finset ℕ), 100 % p ≤ OMA.S_oeis_a343564.a 50 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({53, 59} : Finset ℕ), 100 % p = 88 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (50 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 50 < OMA.S_oeis_a343564.a 50 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({59, 61} : Finset ℕ) ⊆ (Finset.range 102).filter (fun p => p.Prime ∧ (102 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({59, 61} : Finset ℕ), 102 % p ≤ OMA.S_oeis_a343564.a 51 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({59, 61} : Finset ℕ), 102 % p = 84 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (51 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 51 < OMA.S_oeis_a343564.a 51 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({61, 67} : Finset ℕ) ⊆ (Finset.range 104).filter (fun p => p.Prime ∧ (104 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({61, 67} : Finset ℕ), 104 % p ≤ OMA.S_oeis_a343564.a 52 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({61, 67} : Finset ℕ), 104 % p = 80 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (52 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 52 < OMA.S_oeis_a343564.a 52 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({59, 83} : Finset ℕ) ⊆ (Finset.range 106).filter (fun p => p.Prime ∧ (106 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({59, 83} : Finset ℕ), 106 % p ≤ OMA.S_oeis_a343564.a 53 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({59, 83} : Finset ℕ), 106 % p = 70 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (53 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 53 < OMA.S_oeis_a343564.a 53 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({61, 67} : Finset ℕ) ⊆ (Finset.range 108).filter (fun p => p.Prime ∧ (108 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({61, 67} : Finset ℕ), 108 % p ≤ OMA.S_oeis_a343564.a 54 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({61, 67} : Finset ℕ), 108 % p = 88 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (54 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 54 < OMA.S_oeis_a343564.a 54 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({67, 73} : Finset ℕ) ⊆ (Finset.range 110).filter (fun p => p.Prime ∧ (110 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({67, 73} : Finset ℕ), 110 % p ≤ OMA.S_oeis_a343564.a 55 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({67, 73} : Finset ℕ), 110 % p = 80 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (55 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 55 < OMA.S_oeis_a343564.a 55 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({59, 71} : Finset ℕ) ⊆ (Finset.range 112).filter (fun p => p.Prime ∧ (112 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({59, 71} : Finset ℕ), 112 % p ≤ OMA.S_oeis_a343564.a 56 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({59, 71} : Finset ℕ), 112 % p = 94 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (56 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 56 < OMA.S_oeis_a343564.a 56 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({61, 67} : Finset ℕ) ⊆ (Finset.range 114).filter (fun p => p.Prime ∧ (114 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({61, 67} : Finset ℕ), 114 % p ≤ OMA.S_oeis_a343564.a 57 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({61, 67} : Finset ℕ), 114 % p = 100 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (57 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 57 < OMA.S_oeis_a343564.a 57 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({73, 79} : Finset ℕ) ⊆ (Finset.range 116).filter (fun p => p.Prime ∧ (116 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({73, 79} : Finset ℕ), 116 % p ≤ OMA.S_oeis_a343564.a 58 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({73, 79} : Finset ℕ), 116 % p = 80 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (58 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 58 < OMA.S_oeis_a343564.a 58 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({71, 89} : Finset ℕ) ⊆ (Finset.range 118).filter (fun p => p.Prime ∧ (118 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({71, 89} : Finset ℕ), 118 % p ≤ OMA.S_oeis_a343564.a 59 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({71, 89} : Finset ℕ), 118 % p = 76 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (59 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 59 < OMA.S_oeis_a343564.a 59 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({61, 67} : Finset ℕ) ⊆ (Finset.range 120).filter (fun p => p.Prime ∧ (120 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({61, 67} : Finset ℕ), 120 % p ≤ OMA.S_oeis_a343564.a 60 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({61, 67} : Finset ℕ), 120 % p = 112 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (60 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 60 < OMA.S_oeis_a343564.a 60 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({79, 43} : Finset ℕ) ⊆ (Finset.range 122).filter (fun p => p.Prime ∧ (122 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({79, 43} : Finset ℕ), 122 % p ≤ OMA.S_oeis_a343564.a 61 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({79, 43} : Finset ℕ), 122 % p = 79 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (61 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 61 < OMA.S_oeis_a343564.a 61 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({71, 83} : Finset ℕ) ⊆ (Finset.range 124).filter (fun p => p.Prime ∧ (124 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({71, 83} : Finset ℕ), 124 % p ≤ OMA.S_oeis_a343564.a 62 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({71, 83} : Finset ℕ), 124 % p = 94 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (62 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 62 < OMA.S_oeis_a343564.a 62 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({67, 73} : Finset ℕ) ⊆ (Finset.range 126).filter (fun p => p.Prime ∧ (126 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({67, 73} : Finset ℕ), 126 % p ≤ OMA.S_oeis_a343564.a 63 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({67, 73} : Finset ℕ), 126 % p = 112 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (63 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 63 < OMA.S_oeis_a343564.a 63 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({67, 97} : Finset ℕ) ⊆ (Finset.range 128).filter (fun p => p.Prime ∧ (128 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({67, 97} : Finset ℕ), 128 % p ≤ OMA.S_oeis_a343564.a 64 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({67, 97} : Finset ℕ), 128 % p = 92 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (64 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 64 < OMA.S_oeis_a343564.a 64 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({71, 83} : Finset ℕ) ⊆ (Finset.range 130).filter (fun p => p.Prime ∧ (130 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({71, 83} : Finset ℕ), 130 % p ≤ OMA.S_oeis_a343564.a 65 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({71, 83} : Finset ℕ), 130 % p = 106 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (65 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 65 < OMA.S_oeis_a343564.a 65 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({71, 73} : Finset ℕ) ⊆ (Finset.range 132).filter (fun p => p.Prime ∧ (132 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({71, 73} : Finset ℕ), 132 % p ≤ OMA.S_oeis_a343564.a 66 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({71, 73} : Finset ℕ), 132 % p = 120 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (66 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 66 < OMA.S_oeis_a343564.a 66 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({73, 97} : Finset ℕ) ⊆ (Finset.range 134).filter (fun p => p.Prime ∧ (134 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({73, 97} : Finset ℕ), 134 % p ≤ OMA.S_oeis_a343564.a 67 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({73, 97} : Finset ℕ), 134 % p = 98 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (67 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 67 < OMA.S_oeis_a343564.a 67 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({83, 89} : Finset ℕ) ⊆ (Finset.range 136).filter (fun p => p.Prime ∧ (136 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({83, 89} : Finset ℕ), 136 % p ≤ OMA.S_oeis_a343564.a 68 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({83, 89} : Finset ℕ), 136 % p = 100 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (68 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 68 < OMA.S_oeis_a343564.a 68 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({71, 79} : Finset ℕ) ⊆ (Finset.range 138).filter (fun p => p.Prime ∧ (138 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({71, 79} : Finset ℕ), 138 % p ≤ OMA.S_oeis_a343564.a 69 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({71, 79} : Finset ℕ), 138 % p = 126 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (69 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 69 < OMA.S_oeis_a343564.a 69 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({73, 79} : Finset ℕ) ⊆ (Finset.range 140).filter (fun p => p.Prime ∧ (140 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({73, 79} : Finset ℕ), 140 % p ≤ OMA.S_oeis_a343564.a 70 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({73, 79} : Finset ℕ), 140 % p = 128 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (70 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 70 < OMA.S_oeis_a343564.a 70 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({83, 89} : Finset ℕ) ⊆ (Finset.range 142).filter (fun p => p.Prime ∧ (142 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({83, 89} : Finset ℕ), 142 % p ≤ OMA.S_oeis_a343564.a 71 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({83, 89} : Finset ℕ), 142 % p = 112 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (71 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 71 < OMA.S_oeis_a343564.a 71 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({73, 83} : Finset ℕ) ⊆ (Finset.range 144).filter (fun p => p.Prime ∧ (144 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({73, 83} : Finset ℕ), 144 % p ≤ OMA.S_oeis_a343564.a 72 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({73, 83} : Finset ℕ), 144 % p = 132 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (72 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 72 < OMA.S_oeis_a343564.a 72 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({79, 103} : Finset ℕ) ⊆ (Finset.range 146).filter (fun p => p.Prime ∧ (146 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({79, 103} : Finset ℕ), 146 % p ≤ OMA.S_oeis_a343564.a 73 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({79, 103} : Finset ℕ), 146 % p = 110 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (73 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 73 < OMA.S_oeis_a343564.a 73 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({89, 101} : Finset ℕ) ⊆ (Finset.range 148).filter (fun p => p.Prime ∧ (148 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({89, 101} : Finset ℕ), 148 % p ≤ OMA.S_oeis_a343564.a 74 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({89, 101} : Finset ℕ), 148 % p = 106 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (74 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 74 < OMA.S_oeis_a343564.a 74 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({79, 83} : Finset ℕ) ⊆ (Finset.range 150).filter (fun p => p.Prime ∧ (150 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({79, 83} : Finset ℕ), 150 % p ≤ OMA.S_oeis_a343564.a 75 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({79, 83} : Finset ℕ), 150 % p = 138 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (75 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 75 < OMA.S_oeis_a343564.a 75 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({79, 109} : Finset ℕ) ⊆ (Finset.range 152).filter (fun p => p.Prime ∧ (152 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({79, 109} : Finset ℕ), 152 % p ≤ OMA.S_oeis_a343564.a 76 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({79, 109} : Finset ℕ), 152 % p = 116 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (76 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 76 < OMA.S_oeis_a343564.a 76 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({83, 101} : Finset ℕ) ⊆ (Finset.range 154).filter (fun p => p.Prime ∧ (154 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({83, 101} : Finset ℕ), 154 % p ≤ OMA.S_oeis_a343564.a 77 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({83, 101} : Finset ℕ), 154 % p = 124 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (77 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 77 < OMA.S_oeis_a343564.a 77 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({83, 89} : Finset ℕ) ⊆ (Finset.range 156).filter (fun p => p.Prime ∧ (156 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({83, 89} : Finset ℕ), 156 % p ≤ OMA.S_oeis_a343564.a 78 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({83, 89} : Finset ℕ), 156 % p = 140 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (78 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 78 < OMA.S_oeis_a343564.a 78 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({97, 61} : Finset ℕ) ⊆ (Finset.range 158).filter (fun p => p.Prime ∧ (158 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({97, 61} : Finset ℕ), 158 % p ≤ OMA.S_oeis_a343564.a 79 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({97, 61} : Finset ℕ), 158 % p = 97 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (79 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 79 < OMA.S_oeis_a343564.a 79 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({89, 101} : Finset ℕ) ⊆ (Finset.range 160).filter (fun p => p.Prime ∧ (160 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({89, 101} : Finset ℕ), 160 % p ≤ OMA.S_oeis_a343564.a 80 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({89, 101} : Finset ℕ), 160 % p = 130 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (80 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 80 < OMA.S_oeis_a343564.a 80 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({83, 89} : Finset ℕ) ⊆ (Finset.range 162).filter (fun p => p.Prime ∧ (162 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({83, 89} : Finset ℕ), 162 % p ≤ OMA.S_oeis_a343564.a 81 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({83, 89} : Finset ℕ), 162 % p = 152 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (81 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 81 < OMA.S_oeis_a343564.a 81 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({97, 103} : Finset ℕ) ⊆ (Finset.range 164).filter (fun p => p.Prime ∧ (164 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({97, 103} : Finset ℕ), 164 % p ≤ OMA.S_oeis_a343564.a 82 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({97, 103} : Finset ℕ), 164 % p = 128 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (82 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 82 < OMA.S_oeis_a343564.a 82 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({107, 113} : Finset ℕ) ⊆ (Finset.range 166).filter (fun p => p.Prime ∧ (166 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({107, 113} : Finset ℕ), 166 % p ≤ OMA.S_oeis_a343564.a 83 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({107, 113} : Finset ℕ), 166 % p = 112 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (83 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 83 < OMA.S_oeis_a343564.a 83 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({89, 97} : Finset ℕ) ⊆ (Finset.range 168).filter (fun p => p.Prime ∧ (168 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({89, 97} : Finset ℕ), 168 % p ≤ OMA.S_oeis_a343564.a 84 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({89, 97} : Finset ℕ), 168 % p = 150 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (84 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 84 < OMA.S_oeis_a343564.a 84 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({97, 103} : Finset ℕ) ⊆ (Finset.range 170).filter (fun p => p.Prime ∧ (170 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({97, 103} : Finset ℕ), 170 % p ≤ OMA.S_oeis_a343564.a 85 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({97, 103} : Finset ℕ), 170 % p = 140 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (85 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 85 < OMA.S_oeis_a343564.a 85 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({89, 101} : Finset ℕ) ⊆ (Finset.range 172).filter (fun p => p.Prime ∧ (172 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({89, 101} : Finset ℕ), 172 % p ≤ OMA.S_oeis_a343564.a 86 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({89, 101} : Finset ℕ), 172 % p = 154 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (86 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 86 < OMA.S_oeis_a343564.a 86 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({101, 103} : Finset ℕ) ⊆ (Finset.range 174).filter (fun p => p.Prime ∧ (174 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({101, 103} : Finset ℕ), 174 % p ≤ OMA.S_oeis_a343564.a 87 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({101, 103} : Finset ℕ), 174 % p = 144 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (87 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 87 < OMA.S_oeis_a343564.a 87 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({97, 103} : Finset ℕ) ⊆ (Finset.range 176).filter (fun p => p.Prime ∧ (176 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({97, 103} : Finset ℕ), 176 % p ≤ OMA.S_oeis_a343564.a 88 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({97, 103} : Finset ℕ), 176 % p = 152 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (88 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 88 < OMA.S_oeis_a343564.a 88 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({107, 131} : Finset ℕ) ⊆ (Finset.range 178).filter (fun p => p.Prime ∧ (178 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({107, 131} : Finset ℕ), 178 % p ≤ OMA.S_oeis_a343564.a 89 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({107, 131} : Finset ℕ), 178 % p = 118 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (89 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 89 < OMA.S_oeis_a343564.a 89 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({97, 101} : Finset ℕ) ⊆ (Finset.range 180).filter (fun p => p.Prime ∧ (180 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({97, 101} : Finset ℕ), 180 % p ≤ OMA.S_oeis_a343564.a 90 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({97, 101} : Finset ℕ), 180 % p = 162 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (90 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 90 < OMA.S_oeis_a343564.a 90 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({103, 109} : Finset ℕ) ⊆ (Finset.range 182).filter (fun p => p.Prime ∧ (182 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({103, 109} : Finset ℕ), 182 % p ≤ OMA.S_oeis_a343564.a 91 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({103, 109} : Finset ℕ), 182 % p = 152 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (91 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 91 < OMA.S_oeis_a343564.a 91 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({101, 113} : Finset ℕ) ⊆ (Finset.range 184).filter (fun p => p.Prime ∧ (184 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({101, 113} : Finset ℕ), 184 % p ≤ OMA.S_oeis_a343564.a 92 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({101, 113} : Finset ℕ), 184 % p = 154 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (92 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 92 < OMA.S_oeis_a343564.a 92 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({97, 103} : Finset ℕ) ⊆ (Finset.range 186).filter (fun p => p.Prime ∧ (186 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({97, 103} : Finset ℕ), 186 % p ≤ OMA.S_oeis_a343564.a 93 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({97, 103} : Finset ℕ), 186 % p = 172 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (93 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 93 < OMA.S_oeis_a343564.a 93 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({109, 127} : Finset ℕ) ⊆ (Finset.range 188).filter (fun p => p.Prime ∧ (188 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({109, 127} : Finset ℕ), 188 % p ≤ OMA.S_oeis_a343564.a 94 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({109, 127} : Finset ℕ), 188 % p = 140 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (94 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 94 < OMA.S_oeis_a343564.a 94 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({101, 107} : Finset ℕ) ⊆ (Finset.range 190).filter (fun p => p.Prime ∧ (190 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({101, 107} : Finset ℕ), 190 % p ≤ OMA.S_oeis_a343564.a 95 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({101, 107} : Finset ℕ), 190 % p = 172 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (95 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 95 < OMA.S_oeis_a343564.a 95 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({103, 109} : Finset ℕ) ⊆ (Finset.range 192).filter (fun p => p.Prime ∧ (192 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({103, 109} : Finset ℕ), 192 % p ≤ OMA.S_oeis_a343564.a 96 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({103, 109} : Finset ℕ), 192 % p = 172 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (96 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 96 < OMA.S_oeis_a343564.a 96 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({127, 67} : Finset ℕ) ⊆ (Finset.range 194).filter (fun p => p.Prime ∧ (194 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({127, 67} : Finset ℕ), 194 % p ≤ OMA.S_oeis_a343564.a 97 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({127, 67} : Finset ℕ), 194 % p = 127 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (97 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 97 < OMA.S_oeis_a343564.a 97 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({107, 113} : Finset ℕ) ⊆ (Finset.range 196).filter (fun p => p.Prime ∧ (196 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({107, 113} : Finset ℕ), 196 % p ≤ OMA.S_oeis_a343564.a 98 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({107, 113} : Finset ℕ), 196 % p = 172 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (98 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 98 < OMA.S_oeis_a343564.a 98 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({101, 109} : Finset ℕ) ⊆ (Finset.range 198).filter (fun p => p.Prime ∧ (198 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({101, 109} : Finset ℕ), 198 % p ≤ OMA.S_oeis_a343564.a 99 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({101, 109} : Finset ℕ), 198 % p = 186 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (99 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 99 < OMA.S_oeis_a343564.a 99 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({103, 127} : Finset ℕ) ⊆ (Finset.range 200).filter (fun p => p.Prime ∧ (200 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({103, 127} : Finset ℕ), 200 % p ≤ OMA.S_oeis_a343564.a 100 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({103, 127} : Finset ℕ), 200 % p = 170 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (100 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 100 < OMA.S_oeis_a343564.a 100 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({113, 131} : Finset ℕ) ⊆ (Finset.range 202).filter (fun p => p.Prime ∧ (202 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({113, 131} : Finset ℕ), 202 % p ≤ OMA.S_oeis_a343564.a 101 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({113, 131} : Finset ℕ), 202 % p = 160 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (101 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 101 < OMA.S_oeis_a343564.a 101 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({103, 107} : Finset ℕ) ⊆ (Finset.range 204).filter (fun p => p.Prime ∧ (204 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({103, 107} : Finset ℕ), 204 % p ≤ OMA.S_oeis_a343564.a 102 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({103, 107} : Finset ℕ), 204 % p = 198 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (102 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 102 < OMA.S_oeis_a343564.a 102 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({109, 127} : Finset ℕ) ⊆ (Finset.range 206).filter (fun p => p.Prime ∧ (206 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({109, 127} : Finset ℕ), 206 % p ≤ OMA.S_oeis_a343564.a 103 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({109, 127} : Finset ℕ), 206 % p = 176 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (103 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 103 < OMA.S_oeis_a343564.a 103 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({107, 137} : Finset ℕ) ⊆ (Finset.range 208).filter (fun p => p.Prime ∧ (208 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({107, 137} : Finset ℕ), 208 % p ≤ OMA.S_oeis_a343564.a 104 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({107, 137} : Finset ℕ), 208 % p = 172 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (104 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 104 < OMA.S_oeis_a343564.a 104 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({107, 109} : Finset ℕ) ⊆ (Finset.range 210).filter (fun p => p.Prime ∧ (210 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({107, 109} : Finset ℕ), 210 % p ≤ OMA.S_oeis_a343564.a 105 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({107, 109} : Finset ℕ), 210 % p = 204 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (105 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 105 < OMA.S_oeis_a343564.a 105 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({109, 139} : Finset ℕ) ⊆ (Finset.range 212).filter (fun p => p.Prime ∧ (212 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({109, 139} : Finset ℕ), 212 % p ≤ OMA.S_oeis_a343564.a 106 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({109, 139} : Finset ℕ), 212 % p = 176 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (106 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 106 < OMA.S_oeis_a343564.a 106 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({113, 131} : Finset ℕ) ⊆ (Finset.range 214).filter (fun p => p.Prime ∧ (214 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({113, 131} : Finset ℕ), 214 % p ≤ OMA.S_oeis_a343564.a 107 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({113, 131} : Finset ℕ), 214 % p = 184 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (107 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 107 < OMA.S_oeis_a343564.a 107 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({109, 113} : Finset ℕ) ⊆ (Finset.range 216).filter (fun p => p.Prime ∧ (216 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({109, 113} : Finset ℕ), 216 % p ≤ OMA.S_oeis_a343564.a 108 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({109, 113} : Finset ℕ), 216 % p = 210 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (108 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 108 < OMA.S_oeis_a343564.a 108 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({139, 151} : Finset ℕ) ⊆ (Finset.range 218).filter (fun p => p.Prime ∧ (218 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({139, 151} : Finset ℕ), 218 % p ≤ OMA.S_oeis_a343564.a 109 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({139, 151} : Finset ℕ), 218 % p = 146 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (109 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 109 < OMA.S_oeis_a343564.a 109 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({113, 131} : Finset ℕ) ⊆ (Finset.range 220).filter (fun p => p.Prime ∧ (220 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({113, 131} : Finset ℕ), 220 % p ≤ OMA.S_oeis_a343564.a 110 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({113, 131} : Finset ℕ), 220 % p = 196 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (110 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 110 < OMA.S_oeis_a343564.a 110 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({113, 139} : Finset ℕ) ⊆ (Finset.range 222).filter (fun p => p.Prime ∧ (222 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({113, 139} : Finset ℕ), 222 % p ≤ OMA.S_oeis_a343564.a 111 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({113, 139} : Finset ℕ), 222 % p = 192 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (111 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 111 < OMA.S_oeis_a343564.a 111 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({127, 151} : Finset ℕ) ⊆ (Finset.range 224).filter (fun p => p.Prime ∧ (224 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({127, 151} : Finset ℕ), 224 % p ≤ OMA.S_oeis_a343564.a 112 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({127, 151} : Finset ℕ), 224 % p = 170 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (112 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 112 < OMA.S_oeis_a343564.a 112 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({137, 167} : Finset ℕ) ⊆ (Finset.range 226).filter (fun p => p.Prime ∧ (226 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({137, 167} : Finset ℕ), 226 % p ≤ OMA.S_oeis_a343564.a 113 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({137, 167} : Finset ℕ), 226 % p = 148 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (113 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 113 < OMA.S_oeis_a343564.a 113 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({127, 131} : Finset ℕ) ⊆ (Finset.range 228).filter (fun p => p.Prime ∧ (228 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({127, 131} : Finset ℕ), 228 % p ≤ OMA.S_oeis_a343564.a 114 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({127, 131} : Finset ℕ), 228 % p = 198 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (114 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 114 < OMA.S_oeis_a343564.a 114 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({127, 151} : Finset ℕ) ⊆ (Finset.range 230).filter (fun p => p.Prime ∧ (230 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({127, 151} : Finset ℕ), 230 % p ≤ OMA.S_oeis_a343564.a 115 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({127, 151} : Finset ℕ), 230 % p = 182 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (115 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 115 < OMA.S_oeis_a343564.a 115 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({131, 149} : Finset ℕ) ⊆ (Finset.range 232).filter (fun p => p.Prime ∧ (232 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({131, 149} : Finset ℕ), 232 % p ≤ OMA.S_oeis_a343564.a 116 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({131, 149} : Finset ℕ), 232 % p = 184 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (116 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 116 < OMA.S_oeis_a343564.a 116 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({127, 131} : Finset ℕ) ⊆ (Finset.range 234).filter (fun p => p.Prime ∧ (234 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({127, 131} : Finset ℕ), 234 % p ≤ OMA.S_oeis_a343564.a 117 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({127, 131} : Finset ℕ), 234 % p = 210 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (117 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 117 < OMA.S_oeis_a343564.a 117 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({127, 139} : Finset ℕ) ⊆ (Finset.range 236).filter (fun p => p.Prime ∧ (236 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({127, 139} : Finset ℕ), 236 % p ≤ OMA.S_oeis_a343564.a 118 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({127, 139} : Finset ℕ), 236 % p = 206 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (118 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 118 < OMA.S_oeis_a343564.a 118 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({131, 137} : Finset ℕ) ⊆ (Finset.range 238).filter (fun p => p.Prime ∧ (238 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({131, 137} : Finset ℕ), 238 % p ≤ OMA.S_oeis_a343564.a 119 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({131, 137} : Finset ℕ), 238 % p = 208 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (119 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 119 < OMA.S_oeis_a343564.a 119 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
  · have hsub : ({127, 131} : Finset ℕ) ⊆ (Finset.range 240).filter (fun p => p.Prime ∧ (240 - p).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      all_goals simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    have hle : ∑ p ∈ ({127, 131} : Finset ℕ), 240 % p ≤ OMA.S_oeis_a343564.a 120 := by
      rw [OMA.S_oeis_a343564.a]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; omega)
    have hsum : ∑ p ∈ ({127, 131} : Finset ℕ), 240 % p = 222 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    have hnot : ¬ (120 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by decide
    have hgt : 120 < OMA.S_oeis_a343564.a 120 := by omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hnot
