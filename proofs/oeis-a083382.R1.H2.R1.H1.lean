import OMAReductions.R_oeis_a083382_R1_H2_R1

-- Step oeis-a083382.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a083382.R1.H2.R1
-- Credit: @josusanmartin
-- For each n up to 60 and each row from 2 to n-1 an explicit prime in (row n, (row+1) n] is exhibited and checked by norm_num.

lemma oma_r3 : ∀ row : ℕ, 2 ≤ row → row < 3 → ∃ p : ℕ, p.Prime ∧ row * 3 < p ∧ p ≤ (row + 1) * 3 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩

lemma oma_r4 : ∀ row : ℕ, 2 ≤ row → row < 4 → ∃ p : ℕ, p.Prime ∧ row * 4 < p ∧ p ≤ (row + 1) * 4 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩

lemma oma_r5 : ∀ row : ℕ, 2 ≤ row → row < 5 → ∃ p : ℕ, p.Prime ∧ row * 5 < p ∧ p ≤ (row + 1) * 5 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩

lemma oma_r6 : ∀ row : ℕ, 2 ≤ row → row < 6 → ∃ p : ℕ, p.Prime ∧ row * 6 < p ∧ p ≤ (row + 1) * 6 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩

lemma oma_r7 : ∀ row : ℕ, 2 ≤ row → row < 7 → ∃ p : ℕ, p.Prime ∧ row * 7 < p ∧ p ≤ (row + 1) * 7 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩

lemma oma_r8 : ∀ row : ℕ, 2 ≤ row → row < 8 → ∃ p : ℕ, p.Prime ∧ row * 8 < p ∧ p ≤ (row + 1) * 8 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩

lemma oma_r9 : ∀ row : ℕ, 2 ≤ row → row < 9 → ∃ p : ℕ, p.Prime ∧ row * 9 < p ∧ p ≤ (row + 1) * 9 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩

lemma oma_r10 : ∀ row : ℕ, 2 ≤ row → row < 10 → ∃ p : ℕ, p.Prime ∧ row * 10 < p ∧ p ≤ (row + 1) * 10 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩

lemma oma_r11 : ∀ row : ℕ, 2 ≤ row → row < 11 → ∃ p : ℕ, p.Prime ∧ row * 11 < p ∧ p ≤ (row + 1) * 11 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩

lemma oma_r12 : ∀ row : ℕ, 2 ≤ row → row < 12 → ∃ p : ℕ, p.Prime ∧ row * 12 < p ∧ p ≤ (row + 1) * 12 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩

lemma oma_r13 : ∀ row : ℕ, 2 ≤ row → row < 13 → ∃ p : ℕ, p.Prime ∧ row * 13 < p ∧ p ≤ (row + 1) * 13 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩

lemma oma_r14 : ∀ row : ℕ, 2 ≤ row → row < 14 → ∃ p : ℕ, p.Prime ∧ row * 14 < p ∧ p ≤ (row + 1) * 14 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩

lemma oma_r15 : ∀ row : ℕ, 2 ≤ row → row < 15 → ∃ p : ℕ, p.Prime ∧ row * 15 < p ∧ p ≤ (row + 1) * 15 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩

lemma oma_r16 : ∀ row : ℕ, 2 ≤ row → row < 16 → ∃ p : ℕ, p.Prime ∧ row * 16 < p ∧ p ≤ (row + 1) * 16 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num, by norm_num⟩

lemma oma_r17 : ∀ row : ℕ, 2 ≤ row → row < 17 → ∃ p : ℕ, p.Prime ∧ row * 17 < p ∧ p ≤ (row + 1) * 17 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩

lemma oma_r18 : ∀ row : ℕ, 2 ≤ row → row < 18 → ∃ p : ℕ, p.Prime ∧ row * 18 < p ∧ p ≤ (row + 1) * 18 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩

lemma oma_r19 : ∀ row : ℕ, 2 ≤ row → row < 19 → ∃ p : ℕ, p.Prime ∧ row * 19 < p ∧ p ≤ (row + 1) * 19 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩

lemma oma_r20 : ∀ row : ℕ, 2 ≤ row → row < 20 → ∃ p : ℕ, p.Prime ∧ row * 20 < p ∧ p ≤ (row + 1) * 20 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, by norm_num, by norm_num, by norm_num⟩

lemma oma_r21 : ∀ row : ℕ, 2 ≤ row → row < 21 → ∃ p : ℕ, p.Prime ∧ row * 21 < p ∧ p ≤ (row + 1) * 21 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, by norm_num, by norm_num, by norm_num⟩

lemma oma_r22 : ∀ row : ℕ, 2 ≤ row → row < 22 → ∃ p : ℕ, p.Prime ∧ row * 22 < p ∧ p ≤ (row + 1) * 22 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, by norm_num, by norm_num, by norm_num⟩

lemma oma_r23 : ∀ row : ℕ, 2 ≤ row → row < 23 → ∃ p : ℕ, p.Prime ∧ row * 23 < p ∧ p ≤ (row + 1) * 23 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩

lemma oma_r24 : ∀ row : ℕ, 2 ≤ row → row < 24 → ∃ p : ℕ, p.Prime ∧ row * 24 < p ∧ p ≤ (row + 1) * 24 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, by norm_num, by norm_num, by norm_num⟩

lemma oma_r25 : ∀ row : ℕ, 2 ≤ row → row < 25 → ∃ p : ℕ, p.Prime ∧ row * 25 < p ∧ p ≤ (row + 1) * 25 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, by norm_num, by norm_num, by norm_num⟩

lemma oma_r26 : ∀ row : ℕ, 2 ≤ row → row < 26 → ∃ p : ℕ, p.Prime ∧ row * 26 < p ∧ p ≤ (row + 1) * 26 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩

lemma oma_r27 : ∀ row : ℕ, 2 ≤ row → row < 27 → ∃ p : ℕ, p.Prime ∧ row * 27 < p ∧ p ≤ (row + 1) * 27 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩

lemma oma_r28 : ∀ row : ℕ, 2 ≤ row → row < 28 → ∃ p : ℕ, p.Prime ∧ row * 28 < p ∧ p ≤ (row + 1) * 28 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, by norm_num, by norm_num, by norm_num⟩

lemma oma_r29 : ∀ row : ℕ, 2 ≤ row → row < 29 → ∃ p : ℕ, p.Prime ∧ row * 29 < p ∧ p ≤ (row + 1) * 29 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩

lemma oma_r30 : ∀ row : ℕ, 2 ≤ row → row < 30 → ∃ p : ℕ, p.Prime ∧ row * 30 < p ∧ p ≤ (row + 1) * 30 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩

lemma oma_r31 : ∀ row : ℕ, 2 ≤ row → row < 31 → ∃ p : ℕ, p.Prime ∧ row * 31 < p ∧ p ≤ (row + 1) * 31 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, by norm_num, by norm_num, by norm_num⟩

lemma oma_r32 : ∀ row : ℕ, 2 ≤ row → row < 32 → ∃ p : ℕ, p.Prime ∧ row * 32 < p ∧ p ≤ (row + 1) * 32 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, by norm_num, by norm_num, by norm_num⟩

lemma oma_r33 : ∀ row : ℕ, 2 ≤ row → row < 33 → ∃ p : ℕ, p.Prime ∧ row * 33 < p ∧ p ≤ (row + 1) * 33 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, by norm_num, by norm_num, by norm_num⟩

lemma oma_r34 : ∀ row : ℕ, 2 ≤ row → row < 34 → ∃ p : ℕ, p.Prime ∧ row * 34 < p ∧ p ≤ (row + 1) * 34 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩

lemma oma_r35 : ∀ row : ℕ, 2 ≤ row → row < 35 → ∃ p : ℕ, p.Prime ∧ row * 35 < p ∧ p ≤ (row + 1) * 35 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, by norm_num, by norm_num, by norm_num⟩

lemma oma_r36 : ∀ row : ℕ, 2 ≤ row → row < 36 → ∃ p : ℕ, p.Prime ∧ row * 36 < p ∧ p ≤ (row + 1) * 36 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩

lemma oma_r37 : ∀ row : ℕ, 2 ≤ row → row < 37 → ∃ p : ℕ, p.Prime ∧ row * 37 < p ∧ p ≤ (row + 1) * 37 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩

lemma oma_r38 : ∀ row : ℕ, 2 ≤ row → row < 38 → ∃ p : ℕ, p.Prime ∧ row * 38 < p ∧ p ≤ (row + 1) * 38 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, by norm_num, by norm_num, by norm_num⟩

lemma oma_r39 : ∀ row : ℕ, 2 ≤ row → row < 39 → ∃ p : ℕ, p.Prime ∧ row * 39 < p ∧ p ≤ (row + 1) * 39 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1289, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, by norm_num, by norm_num, by norm_num⟩

lemma oma_r40 : ∀ row : ℕ, 2 ≤ row → row < 40 → ∃ p : ℕ, p.Prime ∧ row * 40 < p ∧ p ≤ (row + 1) * 40 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, by norm_num, by norm_num, by norm_num⟩

lemma oma_r41 : ∀ row : ℕ, 2 ≤ row → row < 41 → ∃ p : ℕ, p.Prime ∧ row * 41 < p ∧ p ≤ (row + 1) * 41 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩

lemma oma_r42 : ∀ row : ℕ, 2 ≤ row → row < 42 → ∃ p : ℕ, p.Prime ∧ row * 42 < p ∧ p ≤ (row + 1) * 42 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, by norm_num, by norm_num, by norm_num⟩

lemma oma_r43 : ∀ row : ℕ, 2 ≤ row → row < 43 → ∃ p : ℕ, p.Prime ∧ row * 43 < p ∧ p ≤ (row + 1) * 43 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, by norm_num, by norm_num, by norm_num⟩

lemma oma_r44 : ∀ row : ℕ, 2 ≤ row → row < 44 → ∃ p : ℕ, p.Prime ∧ row * 44 < p ∧ p ≤ (row + 1) * 44 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, by norm_num, by norm_num, by norm_num⟩

lemma oma_r45 : ∀ row : ℕ, 2 ≤ row → row < 45 → ∃ p : ℕ, p.Prime ∧ row * 45 < p ∧ p ≤ (row + 1) * 45 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1987, by norm_num, by norm_num, by norm_num⟩

lemma oma_r46 : ∀ row : ℕ, 2 ≤ row → row < 46 → ∃ p : ℕ, p.Prime ∧ row * 46 < p ∧ p ≤ (row + 1) * 46 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1289, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2081, by norm_num, by norm_num, by norm_num⟩

lemma oma_r47 : ∀ row : ℕ, 2 ≤ row → row < 47 → ∃ p : ℕ, p.Prime ∧ row * 47 < p ∧ p ≤ (row + 1) * 47 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, by norm_num, by norm_num, by norm_num⟩

lemma oma_r48 : ∀ row : ℕ, 2 ≤ row → row < 48 → ∃ p : ℕ, p.Prime ∧ row * 48 < p ∧ p ≤ (row + 1) * 48 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2267, by norm_num, by norm_num, by norm_num⟩

lemma oma_r49 : ∀ row : ℕ, 2 ≤ row → row < 49 → ∃ p : ℕ, p.Prime ∧ row * 49 < p ∧ p ≤ (row + 1) * 49 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2357, by norm_num, by norm_num, by norm_num⟩

lemma oma_r50 : ∀ row : ℕ, 2 ≤ row → row < 50 → ∃ p : ℕ, p.Prime ∧ row * 50 < p ∧ p ≤ (row + 1) * 50 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, by norm_num, by norm_num, by norm_num⟩

lemma oma_r51 : ∀ row : ℕ, 2 ≤ row → row < 51 → ∃ p : ℕ, p.Prime ∧ row * 51 < p ∧ p ≤ (row + 1) * 51 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1993, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2143, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2551, by norm_num, by norm_num, by norm_num⟩

lemma oma_r52 : ∀ row : ℕ, 2 ≤ row → row < 52 → ∃ p : ℕ, p.Prime ∧ row * 52 < p ∧ p ≤ (row + 1) * 52 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2341, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2393, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2657, by norm_num, by norm_num, by norm_num⟩

lemma oma_r53 : ∀ row : ℕ, 2 ≤ row → row < 53 → ∃ p : ℕ, p.Prime ∧ row * 53 < p ∧ p ≤ (row + 1) * 53 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2707, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2767, by norm_num, by norm_num, by norm_num⟩

lemma oma_r54 : ∀ row : ℕ, 2 ≤ row → row < 54 → ∃ p : ℕ, p.Prime ∧ row * 54 < p ∧ p ≤ (row + 1) * 54 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2707, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2819, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2879, by norm_num, by norm_num, by norm_num⟩

lemma oma_r55 : ∀ row : ℕ, 2 ≤ row → row < 55 → ∃ p : ℕ, p.Prime ∧ row * 55 < p ∧ p ≤ (row + 1) * 55 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2371, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2819, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2917, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2971, by norm_num, by norm_num, by norm_num⟩

lemma oma_r56 : ∀ row : ℕ, 2 ≤ row → row < 56 → ∃ p : ℕ, p.Prime ∧ row * 56 < p ∧ p ≤ (row + 1) * 56 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1289, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2633, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2689, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2749, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2917, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2969, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3037, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3083, by norm_num, by norm_num, by norm_num⟩

lemma oma_r57 : ∀ row : ℕ, 2 ≤ row → row < 57 → ∃ p : ℕ, p.Prime ∧ row * 57 < p ∧ p ≤ (row + 1) * 57 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2339, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2633, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2851, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2909, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2969, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3023, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3079, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3203, by norm_num, by norm_num, by norm_num⟩

lemma oma_r58 : ∀ row : ℕ, 2 ≤ row → row < 58 → ∃ p : ℕ, p.Prime ∧ row * 58 < p ∧ p ≤ (row + 1) * 58 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2671, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2729, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2843, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2903, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2963, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3079, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3307, by norm_num, by norm_num, by norm_num⟩

lemma oma_r59 : ∀ row : ℕ, 2 ≤ row → row < 59 → ∃ p : ℕ, p.Prime ∧ row * 59 < p ∧ p ≤ (row + 1) * 59 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2371, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2833, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2897, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3079, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3371, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3433, by norm_num, by norm_num, by norm_num⟩

lemma oma_r60 : ∀ row : ℕ, 2 ≤ row → row < 60 → ∃ p : ℕ, p.Prime ∧ row * 60 < p ∧ p ≤ (row + 1) * 60 := by
  intro row h1 h2
  interval_cases row
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2341, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2707, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2833, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3001, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3121, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3541, by norm_num, by norm_num, by norm_num⟩


theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · intro row a b; omega
  · exact oma_r3
  · exact oma_r4
  · exact oma_r5
  · exact oma_r6
  · exact oma_r7
  · exact oma_r8
  · exact oma_r9
  · exact oma_r10
  · exact oma_r11
  · exact oma_r12
  · exact oma_r13
  · exact oma_r14
  · exact oma_r15
  · exact oma_r16
  · exact oma_r17
  · exact oma_r18
  · exact oma_r19
  · exact oma_r20
  · exact oma_r21
  · exact oma_r22
  · exact oma_r23
  · exact oma_r24
  · exact oma_r25
  · exact oma_r26
  · exact oma_r27
  · exact oma_r28
  · exact oma_r29
  · exact oma_r30
  · exact oma_r31
  · exact oma_r32
  · exact oma_r33
  · exact oma_r34
  · exact oma_r35
  · exact oma_r36
  · exact oma_r37
  · exact oma_r38
  · exact oma_r39
  · exact oma_r40
  · exact oma_r41
  · exact oma_r42
  · exact oma_r43
  · exact oma_r44
  · exact oma_r45
  · exact oma_r46
  · exact oma_r47
  · exact oma_r48
  · exact oma_r49
  · exact oma_r50
  · exact oma_r51
  · exact oma_r52
  · exact oma_r53
  · exact oma_r54
  · exact oma_r55
  · exact oma_r56
  · exact oma_r57
  · exact oma_r58
  · exact oma_r59
  · exact oma_r60
