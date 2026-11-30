import OMAReductions.R_oeis_a005843_R2
import Mathlib

/-! A finite check over 3 ≤ n ≤ 51, carried out by kernel evaluation. -/

theorem A005843Small : ∀ n : ℕ, n ≤ 51 → 3 ≤ n →
    ∃ p ∈ Finset.range (2 * n + 1), ∃ q ∈ Finset.range (2 * n + 1),
      p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a005843_R2.H1 :=
  fun n h3 h51 => A005843Small n h51 h3
