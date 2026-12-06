import OMAReductions.R_oeis_a292581_R1

/-!
Erdős–Straus up to 300 by a bounded kernel search: with `y = (n x + d) / (4 x - n)` and `z = n x y / d`,
some `x ≤ n` and `d ≤ 31` give `4/n = 1/x + 1/y + 1/z` for every `1 < n ≤ 300`.
-/

abbrev Q (n x y d : ℕ) := 0 < x ∧ 0 < y ∧ 0 < n * x * y / d ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / (n * x * y / d : ℕ)

lemma T : ∀ n ≤ 300, 1 < n → ∃ x ≤ n, ∃ d ≤ 31, Q n x ((n * x + d) / (4 * x - n)) d := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a292581_R1.H1 := fun n h p =>
  let ⟨_, _, _, _, e⟩ := T n h p
  ⟨_, _, _, e⟩
