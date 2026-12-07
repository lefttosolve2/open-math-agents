import OMAReductions.R_oeis_a155860_R1

/-!
A bounded search checked by the kernel: every odd `10 < m ≤ 300` is `p + 2^x + 3 * 2^y` with an odd prime `p`,
`1 ≤ x ≤ 2` and `1 ≤ y ≤ 5`.
-/

theorem OMA.solution : OMA.R_oeis_a155860_R1.H1 := fun m h o l =>
  have ⟨x, _, y, _, p, _, e⟩ := (by decide +kernel : ∀ m ≤ 300, Odd m ∧ 10 < m → ∃ x ≤ 2, ∃ y ≤ 5, ∃ p ≤ m, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ p + 2 ^ x + 3 * 2 ^ y = m) m h ⟨o, l⟩
  ⟨_, _, _, e⟩
