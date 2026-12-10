import OMAStatements.S_mse_4782732
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  intro n h1 h2 h3
  have key : ∀ n < 100, 7 ≤ n → n % 2 = 1 → ∃ p < 100, ∃ q < 100, p.Prime ∧ q.Prime ∧ n = 3 + p + q := by
    decide +kernel
  obtain ⟨p, -, q, -, hp, hq, e⟩ := key n (by omega) h1 h3
  exact ⟨p, q, hp, hq, e⟩
