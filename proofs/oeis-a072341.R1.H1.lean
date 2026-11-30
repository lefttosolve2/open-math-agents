import OMAReductions.R_oeis_a072341_R1

-- Step oeis-a072341.R1.H1: hypothesis H1 of reduction oeis-a072341.R1
-- Credit: @DataCraftsmanAU
-- Finite range: each case evaluates sigma n and names k <= n with k sigma n + 1 prime.

open OMA.S_oeis_a072341

theorem OMA.solution : OMA.R_oeis_a072341_R1.H1 := by
  intro n hn h
  interval_cases n
  · exact ⟨1, by norm_num, by rw [show sigma 1 = 1 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 2 = 3 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 3 = 4 by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 4 = 7 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 5 = 6 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 6 = 12 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 7 = 8 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 8 = 15 by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 9 = 13 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 10 = 18 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 11 = 12 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 12 = 28 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 13 = 14 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 14 = 24 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 15 = 24 by decide]; norm_num⟩
  · exact ⟨10, by norm_num, by rw [show sigma 16 = 31 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 17 = 18 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 18 = 39 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 19 = 20 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 20 = 42 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 21 = 32 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 22 = 36 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 23 = 24 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 24 = 60 by decide]; norm_num⟩
  · exact ⟨10, by norm_num, by rw [show sigma 25 = 31 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 26 = 42 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 27 = 40 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 28 = 56 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 29 = 30 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 30 = 72 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 31 = 32 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 32 = 63 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 33 = 48 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 34 = 54 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 35 = 48 by decide]; norm_num⟩
  · exact ⟨6, by norm_num, by rw [show sigma 36 = 91 by decide]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [show sigma 37 = 38 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 38 = 60 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 39 = 56 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 40 = 90 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 41 = 42 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 42 = 96 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 43 = 44 by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 44 = 84 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 45 = 78 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 46 = 72 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 47 = 48 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 48 = 124 by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 49 = 57 by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show sigma 50 = 93 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 51 = 72 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 52 = 98 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 53 = 54 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 54 = 120 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 55 = 72 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 56 = 120 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show sigma 57 = 80 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 58 = 90 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show sigma 59 = 60 by decide]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show sigma 60 = 168 by decide]; norm_num⟩
