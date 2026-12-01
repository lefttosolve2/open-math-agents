import OMAReductions.R_oeis_a077510_R1

-- Credit: @BerndAureliusBelmont
-- Finite check over 5 < k ≤ 300: q is the next prime after k. For k < 43 the bound
-- q ≤ k + π(k) is decided directly; for k ≥ 43 we use π(k) ≥ π(43) = 14 and that every prime gap
-- below 315 is at most 14.

namespace OMAHelpA077510

theorem pc_eq (n : ℕ) : Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

set_option maxRecDepth 100000 in
theorem pi43 : 14 ≤ Nat.primeCounting 43 := by
  rw [pc_eq]; decide

theorem big (k q : ℕ) (hk : 43 ≤ k) (hq : q ≤ k + 14) : q ≤ k + Nat.primeCounting k := by
  have := le_trans pi43 (Nat.monotone_primeCounting hk)
  omega

set_option maxRecDepth 100000 in
theorem small (k q : ℕ) (h : q ≤ k + ((Finset.range (k + 1)).filter Nat.Prime).card) :
    q ≤ k + Nat.primeCounting k := by
  rw [pc_eq]; exact h

end OMAHelpA077510

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a077510_R1.H1 := by
  intro k hk h5
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, OMAHelpA077510.small 6 7 (by decide)⟩
  · exact ⟨11, by norm_num, by norm_num, OMAHelpA077510.small 7 11 (by decide)⟩
  · exact ⟨11, by norm_num, by norm_num, OMAHelpA077510.small 8 11 (by decide)⟩
  · exact ⟨11, by norm_num, by norm_num, OMAHelpA077510.small 9 11 (by decide)⟩
  · exact ⟨11, by norm_num, by norm_num, OMAHelpA077510.small 10 11 (by decide)⟩
  · exact ⟨13, by norm_num, by norm_num, OMAHelpA077510.small 11 13 (by decide)⟩
  · exact ⟨13, by norm_num, by norm_num, OMAHelpA077510.small 12 13 (by decide)⟩
  · exact ⟨17, by norm_num, by norm_num, OMAHelpA077510.small 13 17 (by decide)⟩
  · exact ⟨17, by norm_num, by norm_num, OMAHelpA077510.small 14 17 (by decide)⟩
  · exact ⟨17, by norm_num, by norm_num, OMAHelpA077510.small 15 17 (by decide)⟩
  · exact ⟨17, by norm_num, by norm_num, OMAHelpA077510.small 16 17 (by decide)⟩
  · exact ⟨19, by norm_num, by norm_num, OMAHelpA077510.small 17 19 (by decide)⟩
  · exact ⟨19, by norm_num, by norm_num, OMAHelpA077510.small 18 19 (by decide)⟩
  · exact ⟨23, by norm_num, by norm_num, OMAHelpA077510.small 19 23 (by decide)⟩
  · exact ⟨23, by norm_num, by norm_num, OMAHelpA077510.small 20 23 (by decide)⟩
  · exact ⟨23, by norm_num, by norm_num, OMAHelpA077510.small 21 23 (by decide)⟩
  · exact ⟨23, by norm_num, by norm_num, OMAHelpA077510.small 22 23 (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, OMAHelpA077510.small 23 29 (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, OMAHelpA077510.small 24 29 (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, OMAHelpA077510.small 25 29 (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, OMAHelpA077510.small 26 29 (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, OMAHelpA077510.small 27 29 (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, OMAHelpA077510.small 28 29 (by decide)⟩
  · exact ⟨31, by norm_num, by norm_num, OMAHelpA077510.small 29 31 (by decide)⟩
  · exact ⟨31, by norm_num, by norm_num, OMAHelpA077510.small 30 31 (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, OMAHelpA077510.small 31 37 (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, OMAHelpA077510.small 32 37 (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, OMAHelpA077510.small 33 37 (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, OMAHelpA077510.small 34 37 (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, OMAHelpA077510.small 35 37 (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, OMAHelpA077510.small 36 37 (by decide)⟩
  · exact ⟨41, by norm_num, by norm_num, OMAHelpA077510.small 37 41 (by decide)⟩
  · exact ⟨41, by norm_num, by norm_num, OMAHelpA077510.small 38 41 (by decide)⟩
  · exact ⟨41, by norm_num, by norm_num, OMAHelpA077510.small 39 41 (by decide)⟩
  · exact ⟨41, by norm_num, by norm_num, OMAHelpA077510.small 40 41 (by decide)⟩
  · exact ⟨43, by norm_num, by norm_num, OMAHelpA077510.small 41 43 (by decide)⟩
  · exact ⟨43, by norm_num, by norm_num, OMAHelpA077510.small 42 43 (by decide)⟩
  · exact ⟨47, by norm_num, by norm_num, OMAHelpA077510.big 43 47 (by norm_num) (by norm_num)⟩
  · exact ⟨47, by norm_num, by norm_num, OMAHelpA077510.big 44 47 (by norm_num) (by norm_num)⟩
  · exact ⟨47, by norm_num, by norm_num, OMAHelpA077510.big 45 47 (by norm_num) (by norm_num)⟩
  · exact ⟨47, by norm_num, by norm_num, OMAHelpA077510.big 46 47 (by norm_num) (by norm_num)⟩
  · exact ⟨53, by norm_num, by norm_num, OMAHelpA077510.big 47 53 (by norm_num) (by norm_num)⟩
  · exact ⟨53, by norm_num, by norm_num, OMAHelpA077510.big 48 53 (by norm_num) (by norm_num)⟩
  · exact ⟨53, by norm_num, by norm_num, OMAHelpA077510.big 49 53 (by norm_num) (by norm_num)⟩
  · exact ⟨53, by norm_num, by norm_num, OMAHelpA077510.big 50 53 (by norm_num) (by norm_num)⟩
  · exact ⟨53, by norm_num, by norm_num, OMAHelpA077510.big 51 53 (by norm_num) (by norm_num)⟩
  · exact ⟨53, by norm_num, by norm_num, OMAHelpA077510.big 52 53 (by norm_num) (by norm_num)⟩
  · exact ⟨59, by norm_num, by norm_num, OMAHelpA077510.big 53 59 (by norm_num) (by norm_num)⟩
  · exact ⟨59, by norm_num, by norm_num, OMAHelpA077510.big 54 59 (by norm_num) (by norm_num)⟩
  · exact ⟨59, by norm_num, by norm_num, OMAHelpA077510.big 55 59 (by norm_num) (by norm_num)⟩
  · exact ⟨59, by norm_num, by norm_num, OMAHelpA077510.big 56 59 (by norm_num) (by norm_num)⟩
  · exact ⟨59, by norm_num, by norm_num, OMAHelpA077510.big 57 59 (by norm_num) (by norm_num)⟩
  · exact ⟨59, by norm_num, by norm_num, OMAHelpA077510.big 58 59 (by norm_num) (by norm_num)⟩
  · exact ⟨61, by norm_num, by norm_num, OMAHelpA077510.big 59 61 (by norm_num) (by norm_num)⟩
  · exact ⟨61, by norm_num, by norm_num, OMAHelpA077510.big 60 61 (by norm_num) (by norm_num)⟩
  · exact ⟨67, by norm_num, by norm_num, OMAHelpA077510.big 61 67 (by norm_num) (by norm_num)⟩
  · exact ⟨67, by norm_num, by norm_num, OMAHelpA077510.big 62 67 (by norm_num) (by norm_num)⟩
  · exact ⟨67, by norm_num, by norm_num, OMAHelpA077510.big 63 67 (by norm_num) (by norm_num)⟩
  · exact ⟨67, by norm_num, by norm_num, OMAHelpA077510.big 64 67 (by norm_num) (by norm_num)⟩
  · exact ⟨67, by norm_num, by norm_num, OMAHelpA077510.big 65 67 (by norm_num) (by norm_num)⟩
  · exact ⟨67, by norm_num, by norm_num, OMAHelpA077510.big 66 67 (by norm_num) (by norm_num)⟩
  · exact ⟨71, by norm_num, by norm_num, OMAHelpA077510.big 67 71 (by norm_num) (by norm_num)⟩
  · exact ⟨71, by norm_num, by norm_num, OMAHelpA077510.big 68 71 (by norm_num) (by norm_num)⟩
  · exact ⟨71, by norm_num, by norm_num, OMAHelpA077510.big 69 71 (by norm_num) (by norm_num)⟩
  · exact ⟨71, by norm_num, by norm_num, OMAHelpA077510.big 70 71 (by norm_num) (by norm_num)⟩
  · exact ⟨73, by norm_num, by norm_num, OMAHelpA077510.big 71 73 (by norm_num) (by norm_num)⟩
  · exact ⟨73, by norm_num, by norm_num, OMAHelpA077510.big 72 73 (by norm_num) (by norm_num)⟩
  · exact ⟨79, by norm_num, by norm_num, OMAHelpA077510.big 73 79 (by norm_num) (by norm_num)⟩
  · exact ⟨79, by norm_num, by norm_num, OMAHelpA077510.big 74 79 (by norm_num) (by norm_num)⟩
  · exact ⟨79, by norm_num, by norm_num, OMAHelpA077510.big 75 79 (by norm_num) (by norm_num)⟩
  · exact ⟨79, by norm_num, by norm_num, OMAHelpA077510.big 76 79 (by norm_num) (by norm_num)⟩
  · exact ⟨79, by norm_num, by norm_num, OMAHelpA077510.big 77 79 (by norm_num) (by norm_num)⟩
  · exact ⟨79, by norm_num, by norm_num, OMAHelpA077510.big 78 79 (by norm_num) (by norm_num)⟩
  · exact ⟨83, by norm_num, by norm_num, OMAHelpA077510.big 79 83 (by norm_num) (by norm_num)⟩
  · exact ⟨83, by norm_num, by norm_num, OMAHelpA077510.big 80 83 (by norm_num) (by norm_num)⟩
  · exact ⟨83, by norm_num, by norm_num, OMAHelpA077510.big 81 83 (by norm_num) (by norm_num)⟩
  · exact ⟨83, by norm_num, by norm_num, OMAHelpA077510.big 82 83 (by norm_num) (by norm_num)⟩
  · exact ⟨89, by norm_num, by norm_num, OMAHelpA077510.big 83 89 (by norm_num) (by norm_num)⟩
  · exact ⟨89, by norm_num, by norm_num, OMAHelpA077510.big 84 89 (by norm_num) (by norm_num)⟩
  · exact ⟨89, by norm_num, by norm_num, OMAHelpA077510.big 85 89 (by norm_num) (by norm_num)⟩
  · exact ⟨89, by norm_num, by norm_num, OMAHelpA077510.big 86 89 (by norm_num) (by norm_num)⟩
  · exact ⟨89, by norm_num, by norm_num, OMAHelpA077510.big 87 89 (by norm_num) (by norm_num)⟩
  · exact ⟨89, by norm_num, by norm_num, OMAHelpA077510.big 88 89 (by norm_num) (by norm_num)⟩
  · exact ⟨97, by norm_num, by norm_num, OMAHelpA077510.big 89 97 (by norm_num) (by norm_num)⟩
  · exact ⟨97, by norm_num, by norm_num, OMAHelpA077510.big 90 97 (by norm_num) (by norm_num)⟩
  · exact ⟨97, by norm_num, by norm_num, OMAHelpA077510.big 91 97 (by norm_num) (by norm_num)⟩
  · exact ⟨97, by norm_num, by norm_num, OMAHelpA077510.big 92 97 (by norm_num) (by norm_num)⟩
  · exact ⟨97, by norm_num, by norm_num, OMAHelpA077510.big 93 97 (by norm_num) (by norm_num)⟩
  · exact ⟨97, by norm_num, by norm_num, OMAHelpA077510.big 94 97 (by norm_num) (by norm_num)⟩
  · exact ⟨97, by norm_num, by norm_num, OMAHelpA077510.big 95 97 (by norm_num) (by norm_num)⟩
  · exact ⟨97, by norm_num, by norm_num, OMAHelpA077510.big 96 97 (by norm_num) (by norm_num)⟩
  · exact ⟨101, by norm_num, by norm_num, OMAHelpA077510.big 97 101 (by norm_num) (by norm_num)⟩
  · exact ⟨101, by norm_num, by norm_num, OMAHelpA077510.big 98 101 (by norm_num) (by norm_num)⟩
  · exact ⟨101, by norm_num, by norm_num, OMAHelpA077510.big 99 101 (by norm_num) (by norm_num)⟩
  · exact ⟨101, by norm_num, by norm_num, OMAHelpA077510.big 100 101 (by norm_num) (by norm_num)⟩
  · exact ⟨103, by norm_num, by norm_num, OMAHelpA077510.big 101 103 (by norm_num) (by norm_num)⟩
  · exact ⟨103, by norm_num, by norm_num, OMAHelpA077510.big 102 103 (by norm_num) (by norm_num)⟩
  · exact ⟨107, by norm_num, by norm_num, OMAHelpA077510.big 103 107 (by norm_num) (by norm_num)⟩
  · exact ⟨107, by norm_num, by norm_num, OMAHelpA077510.big 104 107 (by norm_num) (by norm_num)⟩
  · exact ⟨107, by norm_num, by norm_num, OMAHelpA077510.big 105 107 (by norm_num) (by norm_num)⟩
  · exact ⟨107, by norm_num, by norm_num, OMAHelpA077510.big 106 107 (by norm_num) (by norm_num)⟩
  · exact ⟨109, by norm_num, by norm_num, OMAHelpA077510.big 107 109 (by norm_num) (by norm_num)⟩
  · exact ⟨109, by norm_num, by norm_num, OMAHelpA077510.big 108 109 (by norm_num) (by norm_num)⟩
  · exact ⟨113, by norm_num, by norm_num, OMAHelpA077510.big 109 113 (by norm_num) (by norm_num)⟩
  · exact ⟨113, by norm_num, by norm_num, OMAHelpA077510.big 110 113 (by norm_num) (by norm_num)⟩
  · exact ⟨113, by norm_num, by norm_num, OMAHelpA077510.big 111 113 (by norm_num) (by norm_num)⟩
  · exact ⟨113, by norm_num, by norm_num, OMAHelpA077510.big 112 113 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 113 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 114 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 115 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 116 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 117 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 118 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 119 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 120 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 121 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 122 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 123 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 124 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 125 127 (by norm_num) (by norm_num)⟩
  · exact ⟨127, by norm_num, by norm_num, OMAHelpA077510.big 126 127 (by norm_num) (by norm_num)⟩
  · exact ⟨131, by norm_num, by norm_num, OMAHelpA077510.big 127 131 (by norm_num) (by norm_num)⟩
  · exact ⟨131, by norm_num, by norm_num, OMAHelpA077510.big 128 131 (by norm_num) (by norm_num)⟩
  · exact ⟨131, by norm_num, by norm_num, OMAHelpA077510.big 129 131 (by norm_num) (by norm_num)⟩
  · exact ⟨131, by norm_num, by norm_num, OMAHelpA077510.big 130 131 (by norm_num) (by norm_num)⟩
  · exact ⟨137, by norm_num, by norm_num, OMAHelpA077510.big 131 137 (by norm_num) (by norm_num)⟩
  · exact ⟨137, by norm_num, by norm_num, OMAHelpA077510.big 132 137 (by norm_num) (by norm_num)⟩
  · exact ⟨137, by norm_num, by norm_num, OMAHelpA077510.big 133 137 (by norm_num) (by norm_num)⟩
  · exact ⟨137, by norm_num, by norm_num, OMAHelpA077510.big 134 137 (by norm_num) (by norm_num)⟩
  · exact ⟨137, by norm_num, by norm_num, OMAHelpA077510.big 135 137 (by norm_num) (by norm_num)⟩
  · exact ⟨137, by norm_num, by norm_num, OMAHelpA077510.big 136 137 (by norm_num) (by norm_num)⟩
  · exact ⟨139, by norm_num, by norm_num, OMAHelpA077510.big 137 139 (by norm_num) (by norm_num)⟩
  · exact ⟨139, by norm_num, by norm_num, OMAHelpA077510.big 138 139 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 139 149 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 140 149 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 141 149 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 142 149 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 143 149 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 144 149 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 145 149 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 146 149 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 147 149 (by norm_num) (by norm_num)⟩
  · exact ⟨149, by norm_num, by norm_num, OMAHelpA077510.big 148 149 (by norm_num) (by norm_num)⟩
  · exact ⟨151, by norm_num, by norm_num, OMAHelpA077510.big 149 151 (by norm_num) (by norm_num)⟩
  · exact ⟨151, by norm_num, by norm_num, OMAHelpA077510.big 150 151 (by norm_num) (by norm_num)⟩
  · exact ⟨157, by norm_num, by norm_num, OMAHelpA077510.big 151 157 (by norm_num) (by norm_num)⟩
  · exact ⟨157, by norm_num, by norm_num, OMAHelpA077510.big 152 157 (by norm_num) (by norm_num)⟩
  · exact ⟨157, by norm_num, by norm_num, OMAHelpA077510.big 153 157 (by norm_num) (by norm_num)⟩
  · exact ⟨157, by norm_num, by norm_num, OMAHelpA077510.big 154 157 (by norm_num) (by norm_num)⟩
  · exact ⟨157, by norm_num, by norm_num, OMAHelpA077510.big 155 157 (by norm_num) (by norm_num)⟩
  · exact ⟨157, by norm_num, by norm_num, OMAHelpA077510.big 156 157 (by norm_num) (by norm_num)⟩
  · exact ⟨163, by norm_num, by norm_num, OMAHelpA077510.big 157 163 (by norm_num) (by norm_num)⟩
  · exact ⟨163, by norm_num, by norm_num, OMAHelpA077510.big 158 163 (by norm_num) (by norm_num)⟩
  · exact ⟨163, by norm_num, by norm_num, OMAHelpA077510.big 159 163 (by norm_num) (by norm_num)⟩
  · exact ⟨163, by norm_num, by norm_num, OMAHelpA077510.big 160 163 (by norm_num) (by norm_num)⟩
  · exact ⟨163, by norm_num, by norm_num, OMAHelpA077510.big 161 163 (by norm_num) (by norm_num)⟩
  · exact ⟨163, by norm_num, by norm_num, OMAHelpA077510.big 162 163 (by norm_num) (by norm_num)⟩
  · exact ⟨167, by norm_num, by norm_num, OMAHelpA077510.big 163 167 (by norm_num) (by norm_num)⟩
  · exact ⟨167, by norm_num, by norm_num, OMAHelpA077510.big 164 167 (by norm_num) (by norm_num)⟩
  · exact ⟨167, by norm_num, by norm_num, OMAHelpA077510.big 165 167 (by norm_num) (by norm_num)⟩
  · exact ⟨167, by norm_num, by norm_num, OMAHelpA077510.big 166 167 (by norm_num) (by norm_num)⟩
  · exact ⟨173, by norm_num, by norm_num, OMAHelpA077510.big 167 173 (by norm_num) (by norm_num)⟩
  · exact ⟨173, by norm_num, by norm_num, OMAHelpA077510.big 168 173 (by norm_num) (by norm_num)⟩
  · exact ⟨173, by norm_num, by norm_num, OMAHelpA077510.big 169 173 (by norm_num) (by norm_num)⟩
  · exact ⟨173, by norm_num, by norm_num, OMAHelpA077510.big 170 173 (by norm_num) (by norm_num)⟩
  · exact ⟨173, by norm_num, by norm_num, OMAHelpA077510.big 171 173 (by norm_num) (by norm_num)⟩
  · exact ⟨173, by norm_num, by norm_num, OMAHelpA077510.big 172 173 (by norm_num) (by norm_num)⟩
  · exact ⟨179, by norm_num, by norm_num, OMAHelpA077510.big 173 179 (by norm_num) (by norm_num)⟩
  · exact ⟨179, by norm_num, by norm_num, OMAHelpA077510.big 174 179 (by norm_num) (by norm_num)⟩
  · exact ⟨179, by norm_num, by norm_num, OMAHelpA077510.big 175 179 (by norm_num) (by norm_num)⟩
  · exact ⟨179, by norm_num, by norm_num, OMAHelpA077510.big 176 179 (by norm_num) (by norm_num)⟩
  · exact ⟨179, by norm_num, by norm_num, OMAHelpA077510.big 177 179 (by norm_num) (by norm_num)⟩
  · exact ⟨179, by norm_num, by norm_num, OMAHelpA077510.big 178 179 (by norm_num) (by norm_num)⟩
  · exact ⟨181, by norm_num, by norm_num, OMAHelpA077510.big 179 181 (by norm_num) (by norm_num)⟩
  · exact ⟨181, by norm_num, by norm_num, OMAHelpA077510.big 180 181 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 181 191 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 182 191 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 183 191 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 184 191 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 185 191 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 186 191 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 187 191 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 188 191 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 189 191 (by norm_num) (by norm_num)⟩
  · exact ⟨191, by norm_num, by norm_num, OMAHelpA077510.big 190 191 (by norm_num) (by norm_num)⟩
  · exact ⟨193, by norm_num, by norm_num, OMAHelpA077510.big 191 193 (by norm_num) (by norm_num)⟩
  · exact ⟨193, by norm_num, by norm_num, OMAHelpA077510.big 192 193 (by norm_num) (by norm_num)⟩
  · exact ⟨197, by norm_num, by norm_num, OMAHelpA077510.big 193 197 (by norm_num) (by norm_num)⟩
  · exact ⟨197, by norm_num, by norm_num, OMAHelpA077510.big 194 197 (by norm_num) (by norm_num)⟩
  · exact ⟨197, by norm_num, by norm_num, OMAHelpA077510.big 195 197 (by norm_num) (by norm_num)⟩
  · exact ⟨197, by norm_num, by norm_num, OMAHelpA077510.big 196 197 (by norm_num) (by norm_num)⟩
  · exact ⟨199, by norm_num, by norm_num, OMAHelpA077510.big 197 199 (by norm_num) (by norm_num)⟩
  · exact ⟨199, by norm_num, by norm_num, OMAHelpA077510.big 198 199 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 199 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 200 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 201 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 202 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 203 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 204 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 205 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 206 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 207 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 208 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 209 211 (by norm_num) (by norm_num)⟩
  · exact ⟨211, by norm_num, by norm_num, OMAHelpA077510.big 210 211 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 211 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 212 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 213 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 214 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 215 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 216 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 217 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 218 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 219 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 220 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 221 223 (by norm_num) (by norm_num)⟩
  · exact ⟨223, by norm_num, by norm_num, OMAHelpA077510.big 222 223 (by norm_num) (by norm_num)⟩
  · exact ⟨227, by norm_num, by norm_num, OMAHelpA077510.big 223 227 (by norm_num) (by norm_num)⟩
  · exact ⟨227, by norm_num, by norm_num, OMAHelpA077510.big 224 227 (by norm_num) (by norm_num)⟩
  · exact ⟨227, by norm_num, by norm_num, OMAHelpA077510.big 225 227 (by norm_num) (by norm_num)⟩
  · exact ⟨227, by norm_num, by norm_num, OMAHelpA077510.big 226 227 (by norm_num) (by norm_num)⟩
  · exact ⟨229, by norm_num, by norm_num, OMAHelpA077510.big 227 229 (by norm_num) (by norm_num)⟩
  · exact ⟨229, by norm_num, by norm_num, OMAHelpA077510.big 228 229 (by norm_num) (by norm_num)⟩
  · exact ⟨233, by norm_num, by norm_num, OMAHelpA077510.big 229 233 (by norm_num) (by norm_num)⟩
  · exact ⟨233, by norm_num, by norm_num, OMAHelpA077510.big 230 233 (by norm_num) (by norm_num)⟩
  · exact ⟨233, by norm_num, by norm_num, OMAHelpA077510.big 231 233 (by norm_num) (by norm_num)⟩
  · exact ⟨233, by norm_num, by norm_num, OMAHelpA077510.big 232 233 (by norm_num) (by norm_num)⟩
  · exact ⟨239, by norm_num, by norm_num, OMAHelpA077510.big 233 239 (by norm_num) (by norm_num)⟩
  · exact ⟨239, by norm_num, by norm_num, OMAHelpA077510.big 234 239 (by norm_num) (by norm_num)⟩
  · exact ⟨239, by norm_num, by norm_num, OMAHelpA077510.big 235 239 (by norm_num) (by norm_num)⟩
  · exact ⟨239, by norm_num, by norm_num, OMAHelpA077510.big 236 239 (by norm_num) (by norm_num)⟩
  · exact ⟨239, by norm_num, by norm_num, OMAHelpA077510.big 237 239 (by norm_num) (by norm_num)⟩
  · exact ⟨239, by norm_num, by norm_num, OMAHelpA077510.big 238 239 (by norm_num) (by norm_num)⟩
  · exact ⟨241, by norm_num, by norm_num, OMAHelpA077510.big 239 241 (by norm_num) (by norm_num)⟩
  · exact ⟨241, by norm_num, by norm_num, OMAHelpA077510.big 240 241 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 241 251 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 242 251 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 243 251 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 244 251 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 245 251 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 246 251 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 247 251 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 248 251 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 249 251 (by norm_num) (by norm_num)⟩
  · exact ⟨251, by norm_num, by norm_num, OMAHelpA077510.big 250 251 (by norm_num) (by norm_num)⟩
  · exact ⟨257, by norm_num, by norm_num, OMAHelpA077510.big 251 257 (by norm_num) (by norm_num)⟩
  · exact ⟨257, by norm_num, by norm_num, OMAHelpA077510.big 252 257 (by norm_num) (by norm_num)⟩
  · exact ⟨257, by norm_num, by norm_num, OMAHelpA077510.big 253 257 (by norm_num) (by norm_num)⟩
  · exact ⟨257, by norm_num, by norm_num, OMAHelpA077510.big 254 257 (by norm_num) (by norm_num)⟩
  · exact ⟨257, by norm_num, by norm_num, OMAHelpA077510.big 255 257 (by norm_num) (by norm_num)⟩
  · exact ⟨257, by norm_num, by norm_num, OMAHelpA077510.big 256 257 (by norm_num) (by norm_num)⟩
  · exact ⟨263, by norm_num, by norm_num, OMAHelpA077510.big 257 263 (by norm_num) (by norm_num)⟩
  · exact ⟨263, by norm_num, by norm_num, OMAHelpA077510.big 258 263 (by norm_num) (by norm_num)⟩
  · exact ⟨263, by norm_num, by norm_num, OMAHelpA077510.big 259 263 (by norm_num) (by norm_num)⟩
  · exact ⟨263, by norm_num, by norm_num, OMAHelpA077510.big 260 263 (by norm_num) (by norm_num)⟩
  · exact ⟨263, by norm_num, by norm_num, OMAHelpA077510.big 261 263 (by norm_num) (by norm_num)⟩
  · exact ⟨263, by norm_num, by norm_num, OMAHelpA077510.big 262 263 (by norm_num) (by norm_num)⟩
  · exact ⟨269, by norm_num, by norm_num, OMAHelpA077510.big 263 269 (by norm_num) (by norm_num)⟩
  · exact ⟨269, by norm_num, by norm_num, OMAHelpA077510.big 264 269 (by norm_num) (by norm_num)⟩
  · exact ⟨269, by norm_num, by norm_num, OMAHelpA077510.big 265 269 (by norm_num) (by norm_num)⟩
  · exact ⟨269, by norm_num, by norm_num, OMAHelpA077510.big 266 269 (by norm_num) (by norm_num)⟩
  · exact ⟨269, by norm_num, by norm_num, OMAHelpA077510.big 267 269 (by norm_num) (by norm_num)⟩
  · exact ⟨269, by norm_num, by norm_num, OMAHelpA077510.big 268 269 (by norm_num) (by norm_num)⟩
  · exact ⟨271, by norm_num, by norm_num, OMAHelpA077510.big 269 271 (by norm_num) (by norm_num)⟩
  · exact ⟨271, by norm_num, by norm_num, OMAHelpA077510.big 270 271 (by norm_num) (by norm_num)⟩
  · exact ⟨277, by norm_num, by norm_num, OMAHelpA077510.big 271 277 (by norm_num) (by norm_num)⟩
  · exact ⟨277, by norm_num, by norm_num, OMAHelpA077510.big 272 277 (by norm_num) (by norm_num)⟩
  · exact ⟨277, by norm_num, by norm_num, OMAHelpA077510.big 273 277 (by norm_num) (by norm_num)⟩
  · exact ⟨277, by norm_num, by norm_num, OMAHelpA077510.big 274 277 (by norm_num) (by norm_num)⟩
  · exact ⟨277, by norm_num, by norm_num, OMAHelpA077510.big 275 277 (by norm_num) (by norm_num)⟩
  · exact ⟨277, by norm_num, by norm_num, OMAHelpA077510.big 276 277 (by norm_num) (by norm_num)⟩
  · exact ⟨281, by norm_num, by norm_num, OMAHelpA077510.big 277 281 (by norm_num) (by norm_num)⟩
  · exact ⟨281, by norm_num, by norm_num, OMAHelpA077510.big 278 281 (by norm_num) (by norm_num)⟩
  · exact ⟨281, by norm_num, by norm_num, OMAHelpA077510.big 279 281 (by norm_num) (by norm_num)⟩
  · exact ⟨281, by norm_num, by norm_num, OMAHelpA077510.big 280 281 (by norm_num) (by norm_num)⟩
  · exact ⟨283, by norm_num, by norm_num, OMAHelpA077510.big 281 283 (by norm_num) (by norm_num)⟩
  · exact ⟨283, by norm_num, by norm_num, OMAHelpA077510.big 282 283 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 283 293 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 284 293 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 285 293 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 286 293 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 287 293 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 288 293 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 289 293 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 290 293 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 291 293 (by norm_num) (by norm_num)⟩
  · exact ⟨293, by norm_num, by norm_num, OMAHelpA077510.big 292 293 (by norm_num) (by norm_num)⟩
  · exact ⟨307, by norm_num, by norm_num, OMAHelpA077510.big 293 307 (by norm_num) (by norm_num)⟩
  · exact ⟨307, by norm_num, by norm_num, OMAHelpA077510.big 294 307 (by norm_num) (by norm_num)⟩
  · exact ⟨307, by norm_num, by norm_num, OMAHelpA077510.big 295 307 (by norm_num) (by norm_num)⟩
  · exact ⟨307, by norm_num, by norm_num, OMAHelpA077510.big 296 307 (by norm_num) (by norm_num)⟩
  · exact ⟨307, by norm_num, by norm_num, OMAHelpA077510.big 297 307 (by norm_num) (by norm_num)⟩
  · exact ⟨307, by norm_num, by norm_num, OMAHelpA077510.big 298 307 (by norm_num) (by norm_num)⟩
  · exact ⟨307, by norm_num, by norm_num, OMAHelpA077510.big 299 307 (by norm_num) (by norm_num)⟩
  · exact ⟨307, by norm_num, by norm_num, OMAHelpA077510.big 300 307 (by norm_num) (by norm_num)⟩
