import OMAStatements.S_mse_2515709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2515709.main := by
  intro x h1 hrec n hn
  have h44 : Irrational (Real.sqrt 44) := by
    have hns : ¬ IsSquare (44 : ℕ) := by
      first | decide | (rintro ⟨r, hr⟩; have : r ≤ 7 := (by nlinarith); interval_cases r <;> omega)
    have := (irrational_sqrt_natCast_iff (n := 44)).2 hns
    simpa using this
  have key : ∀ n : ℕ, 1 ≤ n → Irrational (x n) ∧ 0 ≤ x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; exact ⟨h44, Real.sqrt_nonneg _⟩
    | succ m hm ih =>
      rw [hrec m hm]
      refine ⟨?_, Real.sqrt_nonneg _⟩
      rintro ⟨q, hq⟩
      apply ih.1
      refine ⟨(q ^ 2 - 1) / 3, ?_⟩
      have h3 : 0 ≤ 3 * x m + 1 := by linarith [ih.2]
      have hsq := Real.sq_sqrt h3
      rw [← hq] at hsq
      push_cast
      linarith
  exact (key n hn).1
