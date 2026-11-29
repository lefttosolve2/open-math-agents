import OMAStatements.S_oeis_a199331

-- Reduction oeis-a199331.R1 of A199331: positive integers that are not a sum of two semiprimes.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves that the 12 listed integers are not sums of two semiprimes (exhaustive) and gives
-- explicit decompositions for every other 1 <= n <= 120. H1, H2: every even / odd n > 120 is a
-- sum of two semiprimes.

namespace OMA.R_oeis_a199331_R1

open OMA.S_oeis_a199331

def H1 : Prop := ∀ n : ℕ, 120 < n → Even n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

def H2 : Prop := ∀ n : ℕ, 120 < n → Odd n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

lemma semi_ge (a : ℕ) (h : IsSemiprime a) : 4 ≤ a := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  have := hp.two_le
  have := hq.two_le
  nlinarith

lemma semi_dec (a : ℕ) (ha : a < 30) (h : IsSemiprime a) :
    a ∈ ({4, 6, 9, 10, 14, 15, 21, 22, 25, 26} : Finset ℕ) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpl : p < 15 := by nlinarith
  have hql : q < 15 := by nlinarith
  interval_cases p <;> interval_cases q <;> first | omega | decide | (revert hp hq; norm_num)

lemma exc (n : ℕ) (hn : n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ)) :
    ¬ ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  rintro ⟨a, b, ha, hb, hab⟩
  have h4a := semi_ge a ha
  have h4b := semi_ge b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have hle : n ≤ 33 := by omega
  have ma := semi_dec a (by omega) ha
  have mb := semi_dec b (by omega) hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ma mb
  omega

set_option maxHeartbeats 4000000 in
lemma small (n : ℕ) (h1 : 1 ≤ n) (hle : n ≤ 120)
    (hn : n ∉ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ)) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n <;> simp at hn
  · exact ⟨4, 4, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 6, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 6, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 9, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 10, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 9, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 10, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 14, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 15, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 14, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 15, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 14, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 15, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 21, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 22, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 21, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 22, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 25, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 26, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 25, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 26, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 25, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 26, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 26, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 33, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 34, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 35, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 34, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 35, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 38, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 39, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 38, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 39, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨21, 25, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 38, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 39, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 39, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 46, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨25, 26, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 46, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 49, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨15, 39, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 51, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 46, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 51, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 49, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 55, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 51, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 57, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 58, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 57, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 58, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 55, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 62, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 58, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 62, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 65, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨15, 55, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 65, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 62, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 69, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 65, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 69, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨14, 62, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨15, 62, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 74, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 69, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 74, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 77, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨25, 57, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 77, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 74, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨34, 51, ⟨2, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 82, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 77, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 11, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 82, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 85, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 86, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 87, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 86, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 87, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 85, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 17, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 91, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 87, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 93, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 94, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 95, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 94, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 95, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 93, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 94, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 95, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 95, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨15, 91, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨14, 93, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨14, 94, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨14, 95, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 106, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨25, 86, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 106, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨22, 91, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨7, 13, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨21, 93, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 111, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨10, 106, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 111, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨25, 93, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 115, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨9, 111, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a199331.main := by
  intro hA hB n hn
  constructor
  · intro hno
    by_contra hmem
    apply hno
    by_cases hle : n ≤ 120
    · exact small n hn hle hmem
    · rcases Nat.even_or_odd n with he | ho
      · exact hA n (by omega) he
      · exact hB n (by omega) ho
  · exact exc n

end OMA.R_oeis_a199331_R1
