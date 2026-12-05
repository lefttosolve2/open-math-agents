import OMAStatements.S_mse_209589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_209589.main := by
  intro n hn
  have big : ∀ m : ℕ, 4 ≤ m → 2 * m + 3 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      omega
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · interval_cases n <;> simp_all
    · have := big n h4
      omega
  · rintro rfl
    norm_num
