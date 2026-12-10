import OMAReductions.R_oeis_a259940_R1

/-! Step `oeis-a259940.R1.H1`: Goldbach for `A005574` up to `300` — every `a ≤ 300` with
`a^2 + 1` prime and `a > 1` is a sum of two elements of the set, with an explicit
decomposition for each of the 48 such values.  The range is checked in six blocks. -/

private lemma block0 : ∀ a : ℕ, 2 ≤ a → a ≤ 50 → OMA.S_oeis_a259940.InA a → 1 < a →
    ∃ b c : ℕ, OMA.S_oeis_a259940.InA b ∧ OMA.S_oeis_a259940.InA c ∧ a = b + c := by
  intro a hlo hhi hIn h1
  interval_cases a
  · exact ⟨1, 1, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨2, 2, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨2, 4, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 6, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 10, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨2, 14, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 16, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 20, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨2, 24, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨10, 26, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 36, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])

private lemma block1 : ∀ a : ℕ, 51 ≤ a → a ≤ 100 → OMA.S_oeis_a259940.InA a → 1 < a →
    ∃ b c : ℕ, OMA.S_oeis_a259940.InA b ∧ OMA.S_oeis_a259940.InA c ∧ a = b + c := by
  intro a hlo hhi hIn h1
  interval_cases a
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨14, 40, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨2, 54, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨10, 56, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨20, 54, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨10, 74, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨6, 84, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 90, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])

private lemma block2 : ∀ a : ℕ, 101 ≤ a → a ≤ 150 → OMA.S_oeis_a259940.InA a → 1 < a →
    ∃ b c : ℕ, OMA.S_oeis_a259940.InA b ∧ OMA.S_oeis_a259940.InA c ∧ a = b + c := by
  intro a hlo hhi hIn h1
  interval_cases a
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨16, 94, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨6, 110, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 116, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 120, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨2, 124, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 126, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 130, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨16, 130, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 146, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩

private lemma block3 : ∀ a : ℕ, 151 ≤ a → a ≤ 200 → OMA.S_oeis_a259940.InA a → 1 < a →
    ∃ b c : ℕ, OMA.S_oeis_a259940.InA b ∧ OMA.S_oeis_a259940.InA c ∧ a = b + c := by
  intro a hlo hhi hIn h1
  interval_cases a
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨6, 150, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 156, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨10, 160, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨6, 170, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 176, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 180, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])

private lemma block4 : ∀ a : ℕ, 201 ≤ a → a ≤ 250 → OMA.S_oeis_a259940.InA a → 1 < a →
    ∃ b c : ℕ, OMA.S_oeis_a259940.InA b ∧ OMA.S_oeis_a259940.InA c ∧ a = b + c := by
  intro a hlo hhi hIn h1
  interval_cases a
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨20, 184, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨2, 204, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 206, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨14, 210, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨6, 224, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨6, 230, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 236, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨10, 240, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩

private lemma block5 : ∀ a : ℕ, 251 ≤ a → a ≤ 300 → OMA.S_oeis_a259940.InA a → 1 < a →
    ∃ b c : ℕ, OMA.S_oeis_a259940.InA b ∧ OMA.S_oeis_a259940.InA c ∧ a = b + c := by
  intro a hlo hhi hIn h1
  interval_cases a
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨6, 250, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 256, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 260, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨6, 264, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨10, 270, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨4, 280, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact absurd hIn (by norm_num [OMA.S_oeis_a259940.InA])
  · exact ⟨16, 284, by norm_num [OMA.S_oeis_a259940.InA], by norm_num [OMA.S_oeis_a259940.InA], by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a259940_R1.H1 := by
  intro a ha hIn h1
  rcases Nat.lt_or_ge a 51 with h | h
  · exact block0 a (by omega) (by omega) hIn h1
  rcases Nat.lt_or_ge a 101 with h | h
  · exact block1 a (by omega) (by omega) hIn h1
  rcases Nat.lt_or_ge a 151 with h | h
  · exact block2 a (by omega) (by omega) hIn h1
  rcases Nat.lt_or_ge a 201 with h | h
  · exact block3 a (by omega) (by omega) hIn h1
  rcases Nat.lt_or_ge a 251 with h | h
  · exact block4 a (by omega) (by omega) hIn h1
  · exact block5 a (by omega) (by omega) hIn h1
