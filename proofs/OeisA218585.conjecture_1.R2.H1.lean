import OMAReductions.R_OeisA218585_conjecture_1_R2

/-! Prime-producing partitions witnessing positivity of A218585 through 100. -/

private theorem partitionWitness {n : ℕ} (x : ℕ) (hx : 1 ≤ x ∧ x ≤ n / 2)
    (hp : Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2)) : 0 < OeisA218585.a n := by
  unfold OeisA218585.a
  apply Finset.sum_pos_iff.mpr
  exact ⟨x, Finset.mem_Icc.mpr hx, by simp only [if_pos hp, Nat.zero_lt_one]⟩

private theorem through11 (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 11) (h8 : n ≠ 8) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 1 (by decide) (show Nat.Prime 3 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 7 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 13 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 19 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 31 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 43 by norm_num)
  · exact (h8 rfl).elim
  · exact partitionWitness 1 (by decide) (show Nat.Prime 73 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 79 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 103 by norm_num)

private theorem through21 (n : ℕ) (hl : 12 ≤ n) (hu : n ≤ 21) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 5 (by decide) (show Nat.Prime 109 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 157 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 163 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 211 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 241 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 229 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 307 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 313 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 349 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 421 by norm_num)

private theorem through31 (n : ℕ) (hl : 22 ≤ n) (hu : n ≤ 31) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 1 (by decide) (show Nat.Prime 463 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 487 by norm_num)
  · exact partitionWitness 7 (by decide) (show Nat.Prime 457 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 601 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 607 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 619 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 757 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 787 by norm_num)
  · exact partitionWitness 7 (by decide) (show Nat.Prime 739 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 877 by norm_num)

private theorem through41 (n : ℕ) (hl : 32 ≤ n) (hu : n ≤ 41) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 3 (by decide) (show Nat.Prime 937 by norm_num)
  · exact partitionWitness 7 (by decide) (show Nat.Prime 907 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 1123 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 1129 by norm_num)
  · exact partitionWitness 7 (by decide) (show Nat.Prime 1093 by norm_num)
  · exact partitionWitness 4 (by decide) (show Nat.Prime 1237 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 1279 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 1483 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 1489 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 1567 by norm_num)

private theorem through51 (n : ℕ) (hl : 42 ≤ n) (hu : n ≤ 51) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 1 (by decide) (show Nat.Prime 1723 by norm_num)
  · exact partitionWitness 4 (by decide) (show Nat.Prime 1693 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 1741 by norm_num)
  · exact partitionWitness 4 (by decide) (show Nat.Prime 1861 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 1987 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 1999 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 2089 by norm_num)
  · exact partitionWitness 4 (by decide) (show Nat.Prime 2221 by norm_num)
  · exact partitionWitness 9 (by decide) (show Nat.Prime 2131 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 2551 by norm_num)

private theorem through61 (n : ℕ) (hl : 52 ≤ n) (hu : n ≤ 61) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 3 (by decide) (show Nat.Prime 2557 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 2707 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 2671 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 2971 by norm_num)
  · exact partitionWitness 9 (by decide) (show Nat.Prime 2713 by norm_num)
  · exact partitionWitness 4 (by decide) (show Nat.Prime 3037 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 3307 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 3313 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 3541 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 3547 by norm_num)

private theorem through71 (n : ℕ) (hl : 62 ≤ n) (hu : n ≤ 71) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 5 (by decide) (show Nat.Prime 3559 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 3907 by norm_num)
  · exact partitionWitness 7 (by decide) (show Nat.Prime 3697 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 4099 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 4051 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 4423 by norm_num)
  · exact partitionWitness 9 (by decide) (show Nat.Prime 4093 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 4441 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 4831 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 4903 by norm_num)

private theorem through81 (n : ℕ) (hl : 72 ≤ n) (hu : n ≤ 81) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 1 (by decide) (show Nat.Prime 5113 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 5119 by norm_num)
  · exact partitionWitness 11 (by decide) (show Nat.Prime 4783 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 5479 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 5701 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 5779 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 6007 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 6163 by norm_num)
  · exact partitionWitness 11 (by decide) (show Nat.Prime 5641 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 6481 by norm_num)

private theorem through91 (n : ℕ) (hl : 82 ≤ n) (hu : n ≤ 91) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 7 (by decide) (show Nat.Prime 6199 by norm_num)
  · exact partitionWitness 6 (by decide) (show Nat.Prime 6427 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 6661 by norm_num)
  · exact partitionWitness 7 (by decide) (show Nat.Prime 6679 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 6991 by norm_num)
  · exact partitionWitness 4 (by decide) (show Nat.Prime 7237 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 7489 by norm_num)
  · exact partitionWitness 12 (by decide) (show Nat.Prime 6997 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 8011 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 8191 by norm_num)

private theorem through100 (n : ℕ) (hl : 92 ≤ n) (hu : n ≤ 100) :
    0 < OeisA218585.a n := by
  interval_cases n
  · exact partitionWitness 9 (by decide) (show Nat.Prime 7717 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 8467 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 8563 by norm_num)
  · exact partitionWitness 2 (by decide) (show Nat.Prime 8839 by norm_num)
  · exact partitionWitness 5 (by decide) (show Nat.Prime 8761 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 9127 by norm_num)
  · exact partitionWitness 3 (by decide) (show Nat.Prime 9319 by norm_num)
  · exact partitionWitness 4 (by decide) (show Nat.Prime 9421 by norm_num)
  · exact partitionWitness 1 (by decide) (show Nat.Prime 9901 by norm_num)

theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro n hn hbound h8
  by_cases h11 : n ≤ 11
  · exact through11 n (by omega) h11 h8
  by_cases h21 : n ≤ 21
  · exact through21 n (by omega) h21
  by_cases h31 : n ≤ 31
  · exact through31 n (by omega) h31
  by_cases h41 : n ≤ 41
  · exact through41 n (by omega) h41
  by_cases h51 : n ≤ 51
  · exact through51 n (by omega) h51
  by_cases h61 : n ≤ 61
  · exact through61 n (by omega) h61
  by_cases h71 : n ≤ 71
  · exact through71 n (by omega) h71
  by_cases h81 : n ≤ 81
  · exact through81 n (by omega) h81
  by_cases h91 : n ≤ 91
  · exact through91 n (by omega) h91
  exact through100 n (by omega) hbound
