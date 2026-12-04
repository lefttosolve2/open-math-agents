import OMAStatements.S_mse_4046640
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4046640.main := by
  intro x h1 hrec
  have hb : ∀ n, 1 ≤ n → 0 ≤ x n ∧ x n < 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ n hn ih =>
      rw [hrec n hn]
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [ih.2]
  intro n hn
  obtain ⟨h0, h2⟩ := hb n hn
  rw [hrec n hn, Real.lt_sqrt h0]
  nlinarith
