import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2

open CollatzConjecture

def hitsOne : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || hitsOne k (collatzStep n)

theorem witness (k n : ℕ) (h : hitsOne k n = true) :
    ∃ t, collatzStep^[t] n = 1 := by
  induction k generalizing n with
  | zero => exact ⟨0, by simpa [hitsOne] using h⟩
  | succ k ih =>
    simp [hitsOne] at h
    rcases h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2.H1 := by
  have verified : ∀ i : Fin 999, hitsOne 178 (i.val + 1) = true := by decide +kernel
  intro n hn hmax
  simpa [Nat.sub_add_cancel hn] using witness 178 _ (verified ⟨n - 1, by omega⟩)
