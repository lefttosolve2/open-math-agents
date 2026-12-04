import OMAStatements.S_mse_3762025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3762025.main := by
  intro a h1 hr
  have hr' : ∀ k, 1 ≤ k → a (k + 1) = a k ^ 2 + a k := by
    intro k _
    have := hr (k + 1) (by omega)
    simpa using this
  have hpos : ∀ k, 1 ≤ k → 0 < a k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ m hm ih =>
      rw [hr' m hm]
      positivity
  have hsum : ∀ n, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, 1 / (a k + 1) = 2 - 1 / a (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, hr' 1 le_rfl, h1]
      norm_num
    | succ m hm ih =>
      have hp := hpos (m + 1) (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), ih, hr' (m + 1) (by omega)]
      field_simp
      ring
  intro n hn
  rw [hsum n hn]
  have hp := hpos (n + 1) (by omega)
  have : 0 < 1 / a (n + 1) := by positivity
  linarith
