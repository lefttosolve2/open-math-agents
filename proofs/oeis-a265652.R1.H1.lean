import OMAReductions.R_oeis_a265652_R1

-- Step oeis-a265652.R1.H1: finite witness table for m <= 150
-- Credit: @green-notes

private lemma mk_wit (n k m : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) (h3 : OMA.S_oeis_a265652.T n k = m) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ OMA.S_oeis_a265652.T n k = m :=
  ⟨n, k, h1, h2, h3⟩

private lemma chunk_1_25 (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ 25) (h2 : m ≠ 2) (h5 : m ≠ 5) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ OMA.S_oeis_a265652.T n k = m := by
  interval_cases m
  · exact mk_wit 1 1 1 (by decide) (by decide) (by decide)
  · omega
  · exact mk_wit 2 1 3 (by decide) (by decide) (by decide)
  · exact mk_wit 3 1 4 (by decide) (by decide) (by decide)
  · omega
  · exact mk_wit 3 2 6 (by decide) (by decide) (by decide)
  · exact mk_wit 4 1 7 (by decide) (by decide) (by decide)
  · exact mk_wit 5 2 8 (by decide) (by decide) (by decide)
  · exact mk_wit 5 3 9 (by decide) (by decide) (by decide)
  · exact mk_wit 4 3 10 (by decide) (by decide) (by decide)
  · exact mk_wit 7 3 11 (by decide) (by decide) (by decide)
  · exact mk_wit 5 4 12 (by decide) (by decide) (by decide)
  · exact mk_wit 7 5 13 (by decide) (by decide) (by decide)
  · exact mk_wit 7 4 14 (by decide) (by decide) (by decide)
  · exact mk_wit 8 1 15 (by decide) (by decide) (by decide)
  · exact mk_wit 6 4 16 (by decide) (by decide) (by decide)
  · exact mk_wit 6 5 17 (by decide) (by decide) (by decide)
  · exact mk_wit 8 3 18 (by decide) (by decide) (by decide)
  · exact mk_wit 7 6 19 (by decide) (by decide) (by decide)
  · exact mk_wit 8 5 20 (by decide) (by decide) (by decide)
  · exact mk_wit 9 6 21 (by decide) (by decide) (by decide)
  · exact mk_wit 8 7 22 (by decide) (by decide) (by decide)
  · exact mk_wit 11 6 23 (by decide) (by decide) (by decide)
  · exact mk_wit 8 6 24 (by decide) (by decide) (by decide)
  · exact mk_wit 10 7 25 (by decide) (by decide) (by decide)

private lemma chunk_26_50 (m : ℕ) (hlo : 26 ≤ m) (hhi : m ≤ 50) (h2 : m ≠ 2) (h5 : m ≠ 5) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ OMA.S_oeis_a265652.T n k = m := by
  interval_cases m
  · exact mk_wit 11 8 26 (by decide) (by decide) (by decide)
  · exact mk_wit 9 8 27 (by decide) (by decide) (by decide)
  · exact mk_wit 12 1 28 (by decide) (by decide) (by decide)
  · exact mk_wit 11 10 29 (by decide) (by decide) (by decide)
  · exact mk_wit 10 8 30 (by decide) (by decide) (by decide)
  · exact mk_wit 13 10 31 (by decide) (by decide) (by decide)
  · exact mk_wit 15 6 32 (by decide) (by decide) (by decide)
  · exact mk_wit 12 5 33 (by decide) (by decide) (by decide)
  · exact mk_wit 16 3 34 (by decide) (by decide) (by decide)
  · exact mk_wit 12 7 35 (by decide) (by decide) (by decide)
  · exact mk_wit 12 8 36 (by decide) (by decide) (by decide)
  · exact mk_wit 12 9 37 (by decide) (by decide) (by decide)
  · exact mk_wit 15 8 38 (by decide) (by decide) (by decide)
  · exact mk_wit 12 11 39 (by decide) (by decide) (by decide)
  · exact mk_wit 16 6 40 (by decide) (by decide) (by decide)
  · exact mk_wit 13 12 41 (by decide) (by decide) (by decide)
  · exact mk_wit 16 11 42 (by decide) (by decide) (by decide)
  · exact mk_wit 12 10 43 (by decide) (by decide) (by decide)
  · exact mk_wit 16 13 44 (by decide) (by decide) (by decide)
  · exact mk_wit 17 12 45 (by decide) (by decide) (by decide)
  · exact mk_wit 16 10 46 (by decide) (by decide) (by decide)
  · exact mk_wit 15 14 47 (by decide) (by decide) (by decide)
  · exact mk_wit 15 12 48 (by decide) (by decide) (by decide)
  · exact mk_wit 14 12 49 (by decide) (by decide) (by decide)
  · exact mk_wit 18 11 50 (by decide) (by decide) (by decide)

private lemma chunk_51_75 (m : ℕ) (hlo : 51 ≤ m) (hhi : m ≤ 75) (h2 : m ≠ 2) (h5 : m ≠ 5) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ OMA.S_oeis_a265652.T n k = m := by
  interval_cases m
  · exact mk_wit 18 8 51 (by decide) (by decide) (by decide)
  · exact mk_wit 16 12 52 (by decide) (by decide) (by decide)
  · exact mk_wit 20 11 53 (by decide) (by decide) (by decide)
  · exact mk_wit 16 15 54 (by decide) (by decide) (by decide)
  · exact mk_wit 18 12 55 (by decide) (by decide) (by decide)
  · exact mk_wit 18 17 56 (by decide) (by decide) (by decide)
  · exact mk_wit 22 14 57 (by decide) (by decide) (by decide)
  · exact mk_wit 19 18 58 (by decide) (by decide) (by decide)
  · exact mk_wit 18 15 59 (by decide) (by decide) (by decide)
  · exact mk_wit 18 14 60 (by decide) (by decide) (by decide)
  · exact mk_wit 20 19 61 (by decide) (by decide) (by decide)
  · exact mk_wit 21 16 62 (by decide) (by decide) (by decide)
  · exact mk_wit 20 12 63 (by decide) (by decide) (by decide)
  · exact mk_wit 22 16 64 (by decide) (by decide) (by decide)
  · exact mk_wit 23 20 65 (by decide) (by decide) (by decide)
  · exact mk_wit 20 16 66 (by decide) (by decide) (by decide)
  · exact mk_wit 18 16 67 (by decide) (by decide) (by decide)
  · exact mk_wit 27 21 68 (by decide) (by decide) (by decide)
  · exact mk_wit 24 9 69 (by decide) (by decide) (by decide)
  · exact mk_wit 26 16 70 (by decide) (by decide) (by decide)
  · exact mk_wit 24 11 71 (by decide) (by decide) (by decide)
  · exact mk_wit 22 18 72 (by decide) (by decide) (by decide)
  · exact mk_wit 21 20 73 (by decide) (by decide) (by decide)
  · exact mk_wit 32 11 74 (by decide) (by decide) (by decide)
  · exact mk_wit 22 20 75 (by decide) (by decide) (by decide)

private lemma chunk_76_100 (m : ℕ) (hlo : 76 ≤ m) (hhi : m ≤ 100) (h2 : m ≠ 2) (h5 : m ≠ 5) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ OMA.S_oeis_a265652.T n k = m := by
  interval_cases m
  · exact mk_wit 24 16 76 (by decide) (by decide) (by decide)
  · exact mk_wit 24 17 77 (by decide) (by decide) (by decide)
  · exact mk_wit 20 18 78 (by decide) (by decide) (by decide)
  · exact mk_wit 24 19 79 (by decide) (by decide) (by decide)
  · exact mk_wit 24 15 80 (by decide) (by decide) (by decide)
  · exact mk_wit 24 14 81 (by decide) (by decide) (by decide)
  · exact mk_wit 32 19 82 (by decide) (by decide) (by decide)
  · exact mk_wit 24 23 83 (by decide) (by decide) (by decide)
  · exact mk_wit 30 8 84 (by decide) (by decide) (by decide)
  · exact mk_wit 29 28 85 (by decide) (by decide) (by decide)
  · exact mk_wit 28 25 86 (by decide) (by decide) (by decide)
  · exact mk_wit 24 18 87 (by decide) (by decide) (by decide)
  · exact mk_wit 24 21 88 (by decide) (by decide) (by decide)
  · exact mk_wit 28 22 89 (by decide) (by decide) (by decide)
  · exact mk_wit 25 24 90 (by decide) (by decide) (by decide)
  · exact mk_wit 28 20 91 (by decide) (by decide) (by decide)
  · exact mk_wit 28 18 92 (by decide) (by decide) (by decide)
  · exact mk_wit 24 22 93 (by decide) (by decide) (by decide)
  · exact mk_wit 32 21 94 (by decide) (by decide) (by decide)
  · exact mk_wit 24 20 95 (by decide) (by decide) (by decide)
  · exact mk_wit 27 24 96 (by decide) (by decide) (by decide)
  · exact mk_wit 30 25 97 (by decide) (by decide) (by decide)
  · exact mk_wit 32 20 98 (by decide) (by decide) (by decide)
  · exact mk_wit 26 24 99 (by decide) (by decide) (by decide)
  · exact mk_wit 30 16 100 (by decide) (by decide) (by decide)

private lemma chunk_101_125 (m : ℕ) (hlo : 101 ≤ m) (hhi : m ≤ 125) (h2 : m ≠ 2) (h5 : m ≠ 5) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ OMA.S_oeis_a265652.T n k = m := by
  interval_cases m
  · exact mk_wit 30 29 101 (by decide) (by decide) (by decide)
  · exact mk_wit 32 26 102 (by decide) (by decide) (by decide)
  · exact mk_wit 31 30 103 (by decide) (by decide) (by decide)
  · exact mk_wit 33 24 104 (by decide) (by decide) (by decide)
  · exact mk_wit 30 22 105 (by decide) (by decide) (by decide)
  · exact mk_wit 36 10 106 (by decide) (by decide) (by decide)
  · exact mk_wit 34 28 107 (by decide) (by decide) (by decide)
  · exact mk_wit 30 27 108 (by decide) (by decide) (by decide)
  · exact mk_wit 28 24 109 (by decide) (by decide) (by decide)
  · exact mk_wit 33 32 110 (by decide) (by decide) (by decide)
  · exact mk_wit 30 26 111 (by decide) (by decide) (by decide)
  · exact mk_wit 32 28 112 (by decide) (by decide) (by decide)
  · exact mk_wit 38 28 113 (by decide) (by decide) (by decide)
  · exact mk_wit 34 32 114 (by decide) (by decide) (by decide)
  · exact mk_wit 36 16 115 (by decide) (by decide) (by decide)
  · exact mk_wit 33 30 116 (by decide) (by decide) (by decide)
  · exact mk_wit 38 24 117 (by decide) (by decide) (by decide)
  · exact mk_wit 36 27 118 (by decide) (by decide) (by decide)
  · exact mk_wit 36 21 119 (by decide) (by decide) (by decide)
  · exact mk_wit 30 24 120 (by decide) (by decide) (by decide)
  · exact mk_wit 36 25 121 (by decide) (by decide) (by decide)
  · exact mk_wit 36 31 122 (by decide) (by decide) (by decide)
  · exact mk_wit 34 30 123 (by decide) (by decide) (by decide)
  · exact mk_wit 36 22 124 (by decide) (by decide) (by decide)
  · exact mk_wit 30 28 125 (by decide) (by decide) (by decide)

private lemma chunk_126_150 (m : ℕ) (hlo : 126 ≤ m) (hhi : m ≤ 150) (h2 : m ≠ 2) (h5 : m ≠ 5) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ OMA.S_oeis_a265652.T n k = m := by
  interval_cases m
  · exact mk_wit 36 20 126 (by decide) (by decide) (by decide)
  · exact mk_wit 40 37 127 (by decide) (by decide) (by decide)
  · exact mk_wit 37 36 128 (by decide) (by decide) (by decide)
  · exact mk_wit 38 30 129 (by decide) (by decide) (by decide)
  · exact mk_wit 36 26 130 (by decide) (by decide) (by decide)
  · exact mk_wit 41 40 131 (by decide) (by decide) (by decide)
  · exact mk_wit 32 30 132 (by decide) (by decide) (by decide)
  · exact mk_wit 42 37 133 (by decide) (by decide) (by decide)
  · exact mk_wit 43 36 134 (by decide) (by decide) (by decide)
  · exact mk_wit 36 33 135 (by decide) (by decide) (by decide)
  · exact mk_wit 42 35 136 (by decide) (by decide) (by decide)
  · exact mk_wit 40 33 137 (by decide) (by decide) (by decide)
  · exact mk_wit 36 35 138 (by decide) (by decide) (by decide)
  · exact mk_wit 40 28 139 (by decide) (by decide) (by decide)
  · exact mk_wit 36 28 140 (by decide) (by decide) (by decide)
  · exact mk_wit 40 34 141 (by decide) (by decide) (by decide)
  · exact mk_wit 36 34 142 (by decide) (by decide) (by decide)
  · exact mk_wit 39 36 143 (by decide) (by decide) (by decide)
  · exact mk_wit 40 30 144 (by decide) (by decide) (by decide)
  · exact mk_wit 40 39 145 (by decide) (by decide) (by decide)
  · exact mk_wit 49 40 146 (by decide) (by decide) (by decide)
  · exact mk_wit 36 32 147 (by decide) (by decide) (by decide)
  · exact mk_wit 38 36 148 (by decide) (by decide) (by decide)
  · exact mk_wit 46 45 149 (by decide) (by decide) (by decide)
  · exact mk_wit 50 24 150 (by decide) (by decide) (by decide)

theorem OMA.solution : OMA.R_oeis_a265652_R1.H1 := by
  intro m hm hpos h2 h5
  by_cases h25 : m ≤ 25
  · exact chunk_1_25 m (by omega) h25 h2 h5
  by_cases h50 : m ≤ 50
  · exact chunk_26_50 m (by omega) h50 h2 h5
  by_cases h75 : m ≤ 75
  · exact chunk_51_75 m (by omega) h75 h2 h5
  by_cases h100 : m ≤ 100
  · exact chunk_76_100 m (by omega) h100 h2 h5
  by_cases h125 : m ≤ 125
  · exact chunk_101_125 m (by omega) h125 h2 h5
  exact chunk_126_150 m (by omega) hm h2 h5
