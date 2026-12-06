import OMAReductions.R_oeis_a303399_R1

abbrev T (c : ℕ) := c * (c + 1) / 2

abbrev Q (n : ℕ) := ∃ b ≤ 4, ∃ a ≤ b, 5 ^ (4 - b) + 5 ^ (4 - a) ≤ n ∧ ∃ c ≤ 40, 5 ^ (4 - b) + 5 ^ (4 - a) + T (40 - c) ≤ n ∧ ∃ d ≤ 40 - c, n = 5 ^ (4 - b) + 5 ^ (4 - a) + T (40 - c) + T d

theorem A : ∀ n ≤ 500, 1 < n → Q n := by decide +kernel

theorem B : ∀ n ≤ 800, 500 < n → Q n := by decide +kernel

theorem C : ∀ n ≤ 1000, 800 < n → Q n := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a303399_R1.H1 := fun n p q =>
  have ⟨b, _, a, h, _, c, _, _, d, _, e⟩ : Q n := if r : n ≤ 500 then A n r p else if s : n ≤ 800 then B n s (by omega) else C n q (by omega)
  ⟨4 - b, 4 - a, 40 - c, d, by omega, e⟩
