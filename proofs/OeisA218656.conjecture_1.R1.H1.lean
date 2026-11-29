import OMAReductions.R_OeisA218656_conjecture_1_R1

-- Step OeisA218656.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA218656.conjecture_1.R1
-- Credit: @dogaozden

theorem OMA.A218656.key (n x : ℕ) (h1 : 1 ≤ x := by norm_num) (h2 : x ≤ n := by norm_num)
    (hp : Nat.Prime (x ^ 4 + (2 * n + 1 - x) ^ 4) := by norm_num) : 0 < OeisA218656.a n := by
  unfold OeisA218656.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨x, Finset.mem_Icc.2 ⟨h1, h2⟩, by rw [if_pos hp]; norm_num⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA218656_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A218656.key 1 1
  · exact OMA.A218656.key 2 1
  · exact OMA.A218656.key 3 1
  · exact OMA.A218656.key 4 2
  · exact OMA.A218656.key 5 2
  · exact OMA.A218656.key 6 2
  · exact OMA.A218656.key 7 4
  · exact OMA.A218656.key 8 1
  · exact OMA.A218656.key 9 2
  · exact OMA.A218656.key 10 1
  · exact OMA.A218656.key 11 3
  · exact OMA.A218656.key 12 1
  · exact OMA.A218656.key 13 4
  · exact OMA.A218656.key 14 1
  · exact OMA.A218656.key 15 6
  · exact OMA.A218656.key 16 7
  · exact OMA.A218656.key 17 1
  · exact OMA.A218656.key 18 3
  · exact OMA.A218656.key 19 2
  · exact OMA.A218656.key 20 3
  · exact OMA.A218656.key 21 2
  · exact OMA.A218656.key 22 8
  · exact OMA.A218656.key 23 1
  · exact OMA.A218656.key 24 1
  · exact OMA.A218656.key 25 2
  · exact OMA.A218656.key 26 2
  · exact OMA.A218656.key 27 1
  · exact OMA.A218656.key 28 1
  · exact OMA.A218656.key 29 2
  · exact OMA.A218656.key 30 2
  · exact OMA.A218656.key 31 2
  · exact OMA.A218656.key 32 7
  · exact OMA.A218656.key 33 8
  · exact OMA.A218656.key 34 11
  · exact OMA.A218656.key 35 3
  · exact OMA.A218656.key 36 2
  · exact OMA.A218656.key 37 1
  · exact OMA.A218656.key 38 5
  · exact OMA.A218656.key 39 3
  · exact OMA.A218656.key 40 1
  · exact OMA.A218656.key 41 1
  · exact OMA.A218656.key 42 13
  · exact OMA.A218656.key 43 2
  · exact OMA.A218656.key 44 1
  · exact OMA.A218656.key 45 1
  · exact OMA.A218656.key 46 2
  · exact OMA.A218656.key 47 8
  · exact OMA.A218656.key 48 6
  · exact OMA.A218656.key 49 2
  · exact OMA.A218656.key 50 3
  · exact OMA.A218656.key 51 3
  · exact OMA.A218656.key 52 4
  · exact OMA.A218656.key 53 1
  · exact OMA.A218656.key 54 3
  · exact OMA.A218656.key 55 5
  · exact OMA.A218656.key 56 3
  · exact OMA.A218656.key 57 14
  · exact OMA.A218656.key 58 7
  · exact OMA.A218656.key 59 1
  · exact OMA.A218656.key 60 3
