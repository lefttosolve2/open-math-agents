import OMAReductions.R_oeis_a275656_R1

namespace OMA.A275656Window

private def Claim (n : ℕ) : Prop :=
  ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

private theorem block1 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 16) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 0, 0, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 0, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 1, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 1, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 0, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 1, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 1, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 0, 0, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 2, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 2, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 1, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 1, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 2, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 2, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 2, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 1, 2, by decide, by decide, by decide +kernel⟩

private theorem block17 (n : ℕ) (hl : 17 ≤ n) (hu : n ≤ 32) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 0, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 2, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 3, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 3, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 2, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 2, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 3, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 0, 2, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 2, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 3, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 3, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 3, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 0, 2, 3, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 3, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 2, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 0, 0, 4, by decide, by decide, by decide +kernel⟩

private theorem block33 (n : ℕ) (hl : 33 ≤ n) (hu : n ≤ 48) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 4, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 4, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 3, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 3, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 4, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 1, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 3, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 2, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 2, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 4, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 4, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 3, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 2, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 4, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 3, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 1, 6, by decide, by decide, by decide +kernel⟩

private theorem block49 (n : ℕ) (hl : 49 ≤ n) (hu : n ≤ 64) : Claim n := by
  interval_cases n
  · exact ⟨0, 4, 4, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 3, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 4, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 5, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 4, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 4, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 5, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 0, 3, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 4, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 4, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 3, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 5, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 2, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 4, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 5, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 1, 1, 4, by decide, by decide, by decide +kernel⟩

private theorem block65 (n : ℕ) (hl : 65 ≤ n) (hu : n ≤ 80) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 0, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 5, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 5, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 3, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 4, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 4, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 5, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 3, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 6, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 6, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 4, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 5, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 6, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 5, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 5, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 3, 6, by decide, by decide, by decide +kernel⟩

private theorem block81 (n : ℕ) (hl : 81 ≤ n) (hu : n ≤ 96) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 4, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 6, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 3, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 5, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 4, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 6, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 5, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 4, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 6, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 6, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 5, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 3, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 0, 4, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 5, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 6, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 0, 2, 4, by decide, by decide, by decide +kernel⟩

private theorem block97 (n : ℕ) (hl : 97 ≤ n) (hu : n ≤ 112) : Claim n := by
  interval_cases n
  · exact ⟨0, 4, 4, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 6, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 7, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 5, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 6, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 6, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 7, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 0, 4, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 6, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 5, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 4, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 7, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 6, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 6, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 6, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 3, 6, by decide, by decide, by decide +kernel⟩

private theorem block113 (n : ℕ) (hl : 113 ≤ n) (hu : n ≤ 128) : Claim n := by
  interval_cases n
  · exact ⟨2, 0, 1, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 7, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 7, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 5, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 6, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 7, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 6, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 4, 4, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 4, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 6, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 7, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 7, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 3, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 6, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 6, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 0, 0, 8, by decide, by decide, by decide +kernel⟩

private theorem block129 (n : ℕ) (hl : 129 ≤ n) (hu : n ≤ 144) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 8, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 7, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 7, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 5, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 8, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 6, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 7, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 4, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 6, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 8, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 7, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 7, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 6, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 5, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 6, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 1, 5, 6, by decide, by decide, by decide +kernel⟩

private theorem block145 (n : ℕ) (hl : 145 ≤ n) (hu : n ≤ 160) : Claim n := by
  interval_cases n
  · exact ⟨0, 4, 8, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 8, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 7, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 7, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 2, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 7, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 5, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 0, 1, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 6, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 8, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 8, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 7, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 4, 4, 5, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 0, 6, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 7, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 2, 2, 4, by decide, by decide, by decide +kernel⟩

private theorem block161 (n : ℕ) (hl : 161 ≤ n) (hu : n ≤ 176) : Claim n := by
  interval_cases n
  · exact ⟨0, 0, 4, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 8, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 7, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 9, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 8, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 7, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 7, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 4, 4, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 8, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 4, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 8, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 9, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 6, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 8, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 7, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 5, 6, by decide, by decide, by decide +kernel⟩

private theorem block177 (n : ℕ) (hl : 177 ≤ n) (hu : n ≤ 192) : Claim n := by
  interval_cases n
  · exact ⟨0, 4, 4, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 8, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 9, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 7, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 8, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 8, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 1, 9, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 0, 6, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 2, 6, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 7, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 7, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 9, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 3, 5, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 8, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 3, 9, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, 1, 3, 4, by decide, by decide, by decide +kernel⟩

private theorem block193 (n : ℕ) (hl : 193 ≤ n) (hu : n ≤ 200) : Claim n := by
  interval_cases n
  · exact ⟨0, 8, 8, 8, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 6, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 7, 8, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 5, 7, 11, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 6, 12, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 4, 9, 10, by decide, by decide, by decide +kernel⟩
  · exact ⟨0, 6, 9, 9, by decide, by decide, by decide +kernel⟩
  · exact ⟨1, 2, 6, 6, by decide, by decide, by decide +kernel⟩

theorem solve : OMA.R_oeis_a275656_R1.H1 := by
  intro n hn hlo
  by_cases h1 : n ≤ 16
  · exact block1 n (by omega) h1
  by_cases h17 : n ≤ 32
  · exact block17 n (by omega) h17
  by_cases h33 : n ≤ 48
  · exact block33 n (by omega) h33
  by_cases h49 : n ≤ 64
  · exact block49 n (by omega) h49
  by_cases h65 : n ≤ 80
  · exact block65 n (by omega) h65
  by_cases h81 : n ≤ 96
  · exact block81 n (by omega) h81
  by_cases h97 : n ≤ 112
  · exact block97 n (by omega) h97
  by_cases h113 : n ≤ 128
  · exact block113 n (by omega) h113
  by_cases h129 : n ≤ 144
  · exact block129 n (by omega) h129
  by_cases h145 : n ≤ 160
  · exact block145 n (by omega) h145
  by_cases h161 : n ≤ 176
  · exact block161 n (by omega) h161
  by_cases h177 : n ≤ 192
  · exact block177 n (by omega) h177
  exact block193 n (by omega) hn

end OMA.A275656Window

theorem OMA.solution : OMA.R_oeis_a275656_R1.H1 :=
  OMA.A275656Window.solve
