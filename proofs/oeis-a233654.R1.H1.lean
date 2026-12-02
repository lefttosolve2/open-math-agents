import OMAReductions.R_oeis_a233654_R1

-- Step oeis-a233654.R1.H1: hypothesis H1 of reduction oeis-a233654.R1
-- Credit: @ChinesePrince07
-- H1 := ∀ n : ℕ, n ≤ 300 → 1 < n → ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d
-- Proof: an explicit prime p and an explicit k for every n from 2 to 300.

lemma OMA.A233654.s1 : ∑ d ∈ Nat.divisors 1, d = 1 := by decide +kernel

lemma OMA.A233654.s2 : ∑ d ∈ Nat.divisors 2, d = 3 := by decide +kernel

lemma OMA.A233654.s4 : ∑ d ∈ Nat.divisors 4, d = 7 := by decide +kernel

lemma OMA.A233654.s8 : ∑ d ∈ Nat.divisors 8, d = 15 := by decide +kernel

lemma OMA.A233654.s9 : ∑ d ∈ Nat.divisors 9, d = 13 := by decide +kernel

lemma OMA.A233654.s16 : ∑ d ∈ Nat.divisors 16, d = 31 := by decide +kernel

lemma OMA.A233654.s18 : ∑ d ∈ Nat.divisors 18, d = 39 := by decide +kernel

lemma OMA.A233654.s32 : ∑ d ∈ Nat.divisors 32, d = 63 := by decide +kernel

lemma OMA.A233654.s49 : ∑ d ∈ Nat.divisors 49, d = 57 := by decide +kernel

lemma OMA.A233654.s50 : ∑ d ∈ Nat.divisors 50, d = 93 := by decide +kernel

lemma OMA.A233654.s64 : ∑ d ∈ Nat.divisors 64, d = 127 := by decide +kernel

lemma OMA.A233654.s72 : ∑ d ∈ Nat.divisors 72, d = 195 := by decide +kernel

lemma OMA.A233654.s289 : ∑ d ∈ Nat.divisors 289, d = 307 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a233654_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact ⟨3, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨5, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨7, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨7, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨11, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨13, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨13, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨17, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨19, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨19, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨23, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨23, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨13, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨29, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨31, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨31, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨29, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨37, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨37, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨41, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨43, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨43, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨47, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨47, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨37, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨53, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨53, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨43, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨59, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨61, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨61, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨59, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨67, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨67, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨71, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨73, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨73, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨71, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨79, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨79, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨83, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨83, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨73, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨89, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨89, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨79, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨89, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨97, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨97, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨101, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨103, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨103, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨107, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨109, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨109, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨113, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨113, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨103, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨113, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨107, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨109, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨113, by norm_num, by decide, 9, by decide, by rw [OMA.A233654.s9]⟩
  · exact ⟨127, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨127, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨131, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨131, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨97, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨137, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨139, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨139, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨137, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨139, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨109, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨149, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨151, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨151, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨149, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨157, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨157, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨149, by norm_num, by decide, 9, by decide, by rw [OMA.A233654.s9]⟩
  · exact ⟨163, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨163, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨167, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨167, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨157, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨173, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨173, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨163, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨179, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨181, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨181, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨179, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨181, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨151, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨191, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨193, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨193, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨197, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨199, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨199, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨197, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨199, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨193, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨197, by norm_num, by decide, 9, by decide, by rw [OMA.A233654.s9]⟩
  · exact ⟨211, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨211, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨89, by norm_num, by decide, 64, by decide, by rw [OMA.A233654.s64]⟩
  · exact ⟨211, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨181, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨191, by norm_num, by decide, 16, by decide, by rw [OMA.A233654.s16]⟩
  · exact ⟨223, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨223, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨227, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨229, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨229, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨233, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨233, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨223, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨239, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨241, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨241, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨239, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨241, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨211, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨251, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨251, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨241, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨257, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨257, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨223, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨263, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨263, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨229, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨269, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨271, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨271, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨269, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨277, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨277, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨281, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨283, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨283, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨281, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨283, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨277, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨293, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨293, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨283, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨293, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨271, by norm_num, by decide, 16, by decide, by rw [OMA.A233654.s16]⟩
  · exact ⟨241, by norm_num, by decide, 32, by decide, by rw [OMA.A233654.s32]⟩
  · exact ⟨293, by norm_num, by decide, 9, by decide, by rw [OMA.A233654.s9]⟩
  · exact ⟨307, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨307, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨311, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨313, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨313, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨317, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨317, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨307, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨317, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨311, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨313, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨317, by norm_num, by decide, 9, by decide, by rw [OMA.A233654.s9]⟩
  · exact ⟨331, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨331, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨29, by norm_num, by decide, 289, by decide, by rw [OMA.A233654.s289]⟩
  · exact ⟨337, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨337, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨311, by norm_num, by decide, 16, by decide, by rw [OMA.A233654.s16]⟩
  · exact ⟨337, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨331, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨347, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨349, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨349, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨353, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨353, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨163, by norm_num, by decide, 72, by decide, by rw [OMA.A233654.s72]⟩
  · exact ⟨359, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨359, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨349, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨359, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨367, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨367, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨359, by norm_num, by decide, 9, by decide, by rw [OMA.A233654.s9]⟩
  · exact ⟨373, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨373, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨347, by norm_num, by decide, 16, by decide, by rw [OMA.A233654.s16]⟩
  · exact ⟨379, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨379, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨383, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨383, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨373, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨389, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨389, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨379, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨389, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨397, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨397, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨401, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨401, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨367, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨401, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨409, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨409, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨401, by norm_num, by decide, 9, by decide, by rw [OMA.A233654.s9]⟩
  · exact ⟨409, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨379, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨419, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨421, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨421, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨419, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨421, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨367, by norm_num, by decide, 32, by decide, by rw [OMA.A233654.s32]⟩
  · exact ⟨431, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨433, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨433, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨431, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨439, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨439, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨443, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨443, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨433, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨449, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨449, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨439, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨449, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨457, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨457, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨461, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨463, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨463, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨467, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨467, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨457, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨467, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨461, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨463, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨479, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨479, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨421, by norm_num, by decide, 32, by decide, by rw [OMA.A233654.s32]⟩
  · exact ⟨479, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨487, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨487, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨491, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨491, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨457, by norm_num, by decide, 18, by decide, by rw [OMA.A233654.s18]⟩
  · exact ⟨491, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨499, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨499, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨503, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨503, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨313, by norm_num, by decide, 72, by decide, by rw [OMA.A233654.s72]⟩
  · exact ⟨509, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨509, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨499, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨509, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨503, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨457, by norm_num, by decide, 32, by decide, by rw [OMA.A233654.s32]⟩
  · exact ⟨521, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨523, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨523, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨521, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨523, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨439, by norm_num, by decide, 50, by decide, by rw [OMA.A233654.s50]⟩
  · exact ⟨521, by norm_num, by decide, 9, by decide, by rw [OMA.A233654.s9]⟩
  · exact ⟨521, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨523, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨509, by norm_num, by decide, 16, by decide, by rw [OMA.A233654.s16]⟩
  · exact ⟨541, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨541, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨419, by norm_num, by decide, 64, by decide, by rw [OMA.A233654.s64]⟩
  · exact ⟨547, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨547, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨521, by norm_num, by decide, 16, by decide, by rw [OMA.A233654.s16]⟩
  · exact ⟨547, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨541, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨557, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨557, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨547, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨563, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨563, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨373, by norm_num, by decide, 72, by decide, by rw [OMA.A233654.s72]⟩
  · exact ⟨569, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨571, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨571, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨569, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨577, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨577, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨569, by norm_num, by decide, 9, by decide, by rw [OMA.A233654.s9]⟩
  · exact ⟨577, by norm_num, by decide, 4, by decide, by rw [OMA.A233654.s4]⟩
  · exact ⟨571, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨587, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨587, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨577, by norm_num, by decide, 8, by decide, by rw [OMA.A233654.s8]⟩
  · exact ⟨593, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
  · exact ⟨593, by norm_num, by decide, 2, by decide, by rw [OMA.A233654.s2]⟩
  · exact ⟨541, by norm_num, by decide, 49, by decide, by rw [OMA.A233654.s49]⟩
  · exact ⟨599, by norm_num, by decide, 1, by decide, by rw [OMA.A233654.s1]⟩
