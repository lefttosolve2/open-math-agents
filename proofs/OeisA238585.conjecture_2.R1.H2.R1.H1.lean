import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1

-- Step OeisA238585.conjecture_2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA238585.conjecture_2.R1.H2.R1
-- Credit: @markgoho

theorem OMA.nth_of_count (k q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = k) :
    Nat.nth Nat.Prime k = q := by
  rw [← hc, Nat.nth_count hq]

theorem OMA.two_le_a (n p₁ p₂ : ℕ) (h1 : 1 ≤ p₁) (h12 : p₁ < p₂) (h2n : p₂ < n)
    (hp₁ : p₁.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p₁ - 1) ^ 2 + (Nat.nth Nat.Prime (n - 1) - 1) ^ 2))
    (hp₂ : p₂.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p₂ - 1) ^ 2 + (Nat.nth Nat.Prime (n - 1) - 1) ^ 2)) :
    2 ≤ OeisA238585.a n := by
  classical
  rw [OeisA238585.a, Finset.sum_boole]
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ (Finset.Ico 1 n).filter (fun p => p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + (Nat.nth Nat.Prime (n - 1) - 1) ^ 2)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, by omega⟩, hp₁⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h2n⟩, hp₂⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega)] at hc
  exact_mod_cast hc

theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R1.H1 := by
  have e1 : Nat.nth Nat.Prime 1 = 3 := OMA.nth_of_count 1 3 (by norm_num) (by decide +kernel)
  have e2 : Nat.nth Nat.Prime 2 = 5 := OMA.nth_of_count 2 5 (by norm_num) (by decide +kernel)
  have e4 : Nat.nth Nat.Prime 4 = 11 := OMA.nth_of_count 4 11 (by norm_num) (by decide +kernel)
  have e6 : Nat.nth Nat.Prime 6 = 17 := OMA.nth_of_count 6 17 (by norm_num) (by decide +kernel)
  have e7 : Nat.nth Nat.Prime 7 = 19 := OMA.nth_of_count 7 19 (by norm_num) (by decide +kernel)
  have e8 : Nat.nth Nat.Prime 8 = 23 := OMA.nth_of_count 8 23 (by norm_num) (by decide +kernel)
  have e10 : Nat.nth Nat.Prime 10 = 31 := OMA.nth_of_count 10 31 (by norm_num) (by decide +kernel)
  have e12 : Nat.nth Nat.Prime 12 = 41 := OMA.nth_of_count 12 41 (by norm_num) (by decide +kernel)
  have e13 : Nat.nth Nat.Prime 13 = 43 := OMA.nth_of_count 13 43 (by norm_num) (by decide +kernel)
  have e14 : Nat.nth Nat.Prime 14 = 47 := OMA.nth_of_count 14 47 (by norm_num) (by decide +kernel)
  have e15 : Nat.nth Nat.Prime 15 = 53 := OMA.nth_of_count 15 53 (by norm_num) (by decide +kernel)
  have e16 : Nat.nth Nat.Prime 16 = 59 := OMA.nth_of_count 16 59 (by norm_num) (by decide +kernel)
  have e17 : Nat.nth Nat.Prime 17 = 61 := OMA.nth_of_count 17 61 (by norm_num) (by decide +kernel)
  have e19 : Nat.nth Nat.Prime 19 = 71 := OMA.nth_of_count 19 71 (by norm_num) (by decide +kernel)
  have e22 : Nat.nth Nat.Prime 22 = 83 := OMA.nth_of_count 22 83 (by norm_num) (by decide +kernel)
  have e23 : Nat.nth Nat.Prime 23 = 89 := OMA.nth_of_count 23 89 (by norm_num) (by decide +kernel)
  have e24 : Nat.nth Nat.Prime 24 = 97 := OMA.nth_of_count 24 97 (by norm_num) (by decide +kernel)
  have e25 : Nat.nth Nat.Prime 25 = 101 := OMA.nth_of_count 25 101 (by norm_num) (by decide +kernel)
  have e26 : Nat.nth Nat.Prime 26 = 103 := OMA.nth_of_count 26 103 (by norm_num) (by decide +kernel)
  have e27 : Nat.nth Nat.Prime 27 = 107 := OMA.nth_of_count 27 107 (by norm_num) (by decide +kernel)
  have e28 : Nat.nth Nat.Prime 28 = 109 := OMA.nth_of_count 28 109 (by norm_num) (by decide +kernel)
  have e29 : Nat.nth Nat.Prime 29 = 113 := OMA.nth_of_count 29 113 (by norm_num) (by decide +kernel)
  have e30 : Nat.nth Nat.Prime 30 = 127 := OMA.nth_of_count 30 127 (by norm_num) (by decide +kernel)
  have e31 : Nat.nth Nat.Prime 31 = 131 := OMA.nth_of_count 31 131 (by norm_num) (by decide +kernel)
  have e32 : Nat.nth Nat.Prime 32 = 137 := OMA.nth_of_count 32 137 (by norm_num) (by decide +kernel)
  have e33 : Nat.nth Nat.Prime 33 = 139 := OMA.nth_of_count 33 139 (by norm_num) (by decide +kernel)
  have e34 : Nat.nth Nat.Prime 34 = 149 := OMA.nth_of_count 34 149 (by norm_num) (by decide +kernel)
  have e35 : Nat.nth Nat.Prime 35 = 151 := OMA.nth_of_count 35 151 (by norm_num) (by decide +kernel)
  have e36 : Nat.nth Nat.Prime 36 = 157 := OMA.nth_of_count 36 157 (by norm_num) (by decide +kernel)
  have e37 : Nat.nth Nat.Prime 37 = 163 := OMA.nth_of_count 37 163 (by norm_num) (by decide +kernel)
  have e38 : Nat.nth Nat.Prime 38 = 167 := OMA.nth_of_count 38 167 (by norm_num) (by decide +kernel)
  have e39 : Nat.nth Nat.Prime 39 = 173 := OMA.nth_of_count 39 173 (by norm_num) (by decide +kernel)
  have e40 : Nat.nth Nat.Prime 40 = 179 := OMA.nth_of_count 40 179 (by norm_num) (by decide +kernel)
  have e42 : Nat.nth Nat.Prime 42 = 191 := OMA.nth_of_count 42 191 (by norm_num) (by decide +kernel)
  intro n h7 h44 hex
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hex
  interval_cases n
  · omega
  · exact OMA.two_le_a 8 3 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 8 - 1 = 7 from rfl, e2, e7]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 8 - 1 = 7 from rfl, e6, e7]; norm_num⟩
  · exact OMA.two_le_a 9 3 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 9 - 1 = 8 from rfl, e2, e8]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 9 - 1 = 8 from rfl, e6, e8]; norm_num⟩
  · omega
  · omega
  · omega
  · exact OMA.two_le_a 13 2 5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, show 13 - 1 = 12 from rfl, e1, e12]; norm_num⟩ ⟨by norm_num, by rw [show 5 - 1 = 4 from rfl, show 13 - 1 = 12 from rfl, e4, e12]; norm_num⟩
  · exact OMA.two_le_a 14 3 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 14 - 1 = 13 from rfl, e2, e13]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 14 - 1 = 13 from rfl, e6, e13]; norm_num⟩
  · exact OMA.two_le_a 15 3 5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 15 - 1 = 14 from rfl, e2, e14]; norm_num⟩ ⟨by norm_num, by rw [show 5 - 1 = 4 from rfl, show 15 - 1 = 14 from rfl, e4, e14]; norm_num⟩
  · exact OMA.two_le_a 16 2 3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, show 16 - 1 = 15 from rfl, e1, e15]; norm_num⟩ ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 16 - 1 = 15 from rfl, e2, e15]; norm_num⟩
  · exact OMA.two_le_a 17 2 3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, show 17 - 1 = 16 from rfl, e1, e16]; norm_num⟩ ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 17 - 1 = 16 from rfl, e2, e16]; norm_num⟩
  · exact OMA.two_le_a 18 7 11 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 18 - 1 = 17 from rfl, e6, e17]; norm_num⟩ ⟨by norm_num, by rw [show 11 - 1 = 10 from rfl, show 18 - 1 = 17 from rfl, e10, e17]; norm_num⟩
  · omega
  · exact OMA.two_le_a 20 2 5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, show 20 - 1 = 19 from rfl, e1, e19]; norm_num⟩ ⟨by norm_num, by rw [show 5 - 1 = 4 from rfl, show 20 - 1 = 19 from rfl, e4, e19]; norm_num⟩
  · omega
  · omega
  · exact OMA.two_le_a 23 2 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, show 23 - 1 = 22 from rfl, e1, e22]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 23 - 1 = 22 from rfl, e6, e22]; norm_num⟩
  · exact OMA.two_le_a 24 2 23 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, show 24 - 1 = 23 from rfl, e1, e23]; norm_num⟩ ⟨by norm_num, by rw [show 23 - 1 = 22 from rfl, show 24 - 1 = 23 from rfl, e22, e23]; norm_num⟩
  · exact OMA.two_le_a 25 3 5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 25 - 1 = 24 from rfl, e2, e24]; norm_num⟩ ⟨by norm_num, by rw [show 5 - 1 = 4 from rfl, show 25 - 1 = 24 from rfl, e4, e24]; norm_num⟩
  · exact OMA.two_le_a 26 2 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, show 26 - 1 = 25 from rfl, e1, e25]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 26 - 1 = 25 from rfl, e6, e25]; norm_num⟩
  · exact OMA.two_le_a 27 3 23 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 27 - 1 = 26 from rfl, e2, e26]; norm_num⟩ ⟨by norm_num, by rw [show 23 - 1 = 22 from rfl, show 27 - 1 = 26 from rfl, e22, e26]; norm_num⟩
  · exact OMA.two_le_a 28 3 11 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 28 - 1 = 27 from rfl, e2, e27]; norm_num⟩ ⟨by norm_num, by rw [show 11 - 1 = 10 from rfl, show 28 - 1 = 27 from rfl, e10, e27]; norm_num⟩
  · exact OMA.two_le_a 29 3 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 29 - 1 = 28 from rfl, e2, e28]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 29 - 1 = 28 from rfl, e6, e28]; norm_num⟩
  · exact OMA.two_le_a 30 2 3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, show 30 - 1 = 29 from rfl, e1, e29]; norm_num⟩ ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 30 - 1 = 29 from rfl, e2, e29]; norm_num⟩
  · omega
  · exact OMA.two_le_a 32 5 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 5 - 1 = 4 from rfl, show 32 - 1 = 31 from rfl, e4, e31]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 32 - 1 = 31 from rfl, e6, e31]; norm_num⟩
  · exact OMA.two_le_a 33 3 5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 33 - 1 = 32 from rfl, e2, e32]; norm_num⟩ ⟨by norm_num, by rw [show 5 - 1 = 4 from rfl, show 33 - 1 = 32 from rfl, e4, e32]; norm_num⟩
  · exact OMA.two_le_a 34 3 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 34 - 1 = 33 from rfl, e2, e33]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 34 - 1 = 33 from rfl, e6, e33]; norm_num⟩
  · exact OMA.two_le_a 35 3 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 35 - 1 = 34 from rfl, e2, e34]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 35 - 1 = 34 from rfl, e6, e34]; norm_num⟩
  · exact OMA.two_le_a 36 5 13 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 5 - 1 = 4 from rfl, show 36 - 1 = 35 from rfl, e4, e35]; norm_num⟩ ⟨by norm_num, by rw [show 13 - 1 = 12 from rfl, show 36 - 1 = 35 from rfl, e12, e35]; norm_num⟩
  · exact OMA.two_le_a 37 13 17 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 13 - 1 = 12 from rfl, show 37 - 1 = 36 from rfl, e12, e36]; norm_num⟩ ⟨by norm_num, by rw [show 17 - 1 = 16 from rfl, show 37 - 1 = 36 from rfl, e16, e36]; norm_num⟩
  · exact OMA.two_le_a 38 31 37 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 31 - 1 = 30 from rfl, show 38 - 1 = 37 from rfl, e30, e37]; norm_num⟩ ⟨by norm_num, by rw [show 37 - 1 = 36 from rfl, show 38 - 1 = 37 from rfl, e36, e37]; norm_num⟩
  · exact OMA.two_le_a 39 3 11 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 3 - 1 = 2 from rfl, show 39 - 1 = 38 from rfl, e2, e38]; norm_num⟩ ⟨by norm_num, by rw [show 11 - 1 = 10 from rfl, show 39 - 1 = 38 from rfl, e10, e38]; norm_num⟩
  · exact OMA.two_le_a 40 7 23 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 40 - 1 = 39 from rfl, e6, e39]; norm_num⟩ ⟨by norm_num, by rw [show 23 - 1 = 22 from rfl, show 40 - 1 = 39 from rfl, e22, e39]; norm_num⟩
  · exact OMA.two_le_a 41 7 37 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 41 - 1 = 40 from rfl, e6, e40]; norm_num⟩ ⟨by norm_num, by rw [show 37 - 1 = 36 from rfl, show 41 - 1 = 40 from rfl, e36, e40]; norm_num⟩
  · omega
  · exact OMA.two_le_a 43 2 7 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, show 43 - 1 = 42 from rfl, e1, e42]; norm_num⟩ ⟨by norm_num, by rw [show 7 - 1 = 6 from rfl, show 43 - 1 = 42 from rfl, e6, e42]; norm_num⟩
  · omega
