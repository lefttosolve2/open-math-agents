import OMAReductions.R_oeis_a290342_R1

namespace OMA.A290342Certificate

private def Claim (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n


private theorem block3 (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 18) : Claim n := by
  interval_cases n
  · exact ⟨0, 1, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 1, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 1, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 4, by decide, by decide, by decide +kernel⟩

private theorem block19 (n : ℕ) (hl : 19 ≤ n) (hu : n ≤ 34) : Claim n := by
  interval_cases n
  · exact ⟨0, 3, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 1, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 1, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 3, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 5, by decide, by decide, by decide +kernel⟩

private theorem block35 (n : ℕ) (hl : 35 ≤ n) (hu : n ≤ 50) : Claim n := by
  interval_cases n
  · exact ⟨0, 4, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨6, 1, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 4, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨4, 3, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 3, 7, by decide, by decide, by decide +kernel⟩

private theorem block51 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 66) : Claim n := by
  interval_cases n
  · exact ⟨0, 5, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 5, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨6, 1, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 4, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 2, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 5, 5, by decide, by decide, by decide +kernel⟩

private theorem block67 (n : ℕ) (hl : 67 ≤ n) (hu : n ≤ 82) : Claim n := by
  interval_cases n
  · exact ⟨2, 2, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨4, 3, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 5, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 6, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 5, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 4, by decide, by decide, by decide +kernel⟩

private theorem block83 (n : ℕ) (hl : 83 ≤ n) (hu : n ≤ 98) : Claim n := by
  interval_cases n
  · exact ⟨1, 6, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 4, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 1, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 2, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 4, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨6, 5, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 11, by decide, by decide, by decide +kernel⟩

private theorem block99 (n : ℕ) (hl : 99 ≤ n) (hu : n ≤ 114) : Claim n := by
  interval_cases n
  · exact ⟨0, 2, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 7, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 2, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 5, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 14, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 4, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 6, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 14, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 14, by decide, by decide, by decide +kernel⟩

private theorem block115 (n : ℕ) (hl : 115 ≤ n) (hu : n ≤ 130) : Claim n := by
  interval_cases n
  · exact ⟨4, 2, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 6, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 7, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 6, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 15, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 14, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 14, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 5, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 15, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 8, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 8, 1, by decide, by decide, by decide +kernel⟩

private theorem block131 (n : ℕ) (hl : 131 ≤ n) (hu : n ≤ 146) : Claim n := by
  interval_cases n
  · exact ⟨0, 8, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 8, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 8, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 7, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 6, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 14, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 8, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 5, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 4, 14, by decide, by decide, by decide +kernel⟩

private theorem block147 (n : ℕ) (hl : 147 ≤ n) (hu : n ≤ 162) : Claim n := by
  interval_cases n
  · exact ⟨2, 7, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 2, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 8, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 6, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 15, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 17, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 8, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 8, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 3, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 1, 17, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 8, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 17, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 17, by decide, by decide, by decide +kernel⟩

private theorem block163 (n : ℕ) (hl : 163 ≤ n) (hu : n ≤ 178) : Claim n := by
  interval_cases n
  · exact ⟨0, 6, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 9, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 9, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 6, 13, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 4, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 15, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 17, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 9, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 18, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 18, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 3, 17, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 14, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 6, 14, by decide, by decide, by decide +kernel⟩

private theorem block179 (n : ℕ) (hl : 179 ≤ n) (hu : n ≤ 194) : Claim n := by
  interval_cases n
  · exact ⟨0, 2, 18, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 18, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 6, 14, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 1, 18, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 8, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 8, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 17, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 5, 16, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 2, 18, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 18, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 9, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 9, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 19, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 19, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 8, 11, by decide, by decide, by decide +kernel⟩

private theorem block195 (n : ℕ) (hl : 195 ≤ n) (hu : n ≤ 200) : Claim n := by
  interval_cases n
  · exact ⟨1, 8, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 1, 19, by decide, by decide, by decide +kernel⟩
  · exact ⟨5, 9, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 19, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 19, by decide, by decide, by decide +kernel⟩
  · exact ⟨6, 7, 11, by decide, by decide, by decide +kernel⟩

theorem solve : OMA.R_oeis_a290342_R1.H1 := by
  intro n hn hlo
  by_cases h3 : n ≤ 18
  · exact block3 n (by omega) h3
  by_cases h19 : n ≤ 34
  · exact block19 n (by omega) h19
  by_cases h35 : n ≤ 50
  · exact block35 n (by omega) h35
  by_cases h51 : n ≤ 66
  · exact block51 n (by omega) h51
  by_cases h67 : n ≤ 82
  · exact block67 n (by omega) h67
  by_cases h83 : n ≤ 98
  · exact block83 n (by omega) h83
  by_cases h99 : n ≤ 114
  · exact block99 n (by omega) h99
  by_cases h115 : n ≤ 130
  · exact block115 n (by omega) h115
  by_cases h131 : n ≤ 146
  · exact block131 n (by omega) h131
  by_cases h147 : n ≤ 162
  · exact block147 n (by omega) h147
  by_cases h163 : n ≤ 178
  · exact block163 n (by omega) h163
  by_cases h179 : n ≤ 194
  · exact block179 n (by omega) h179
  exact block195 n (by omega) hn

end OMA.A290342Certificate

theorem OMA.solution : OMA.R_oeis_a290342_R1.H1 :=
  OMA.A290342Certificate.solve
