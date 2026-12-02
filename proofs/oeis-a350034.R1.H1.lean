import OMAReductions.R_oeis_a350034_R1

-- Step oeis-a350034.R1.H1: hypothesis H1 of reduction oeis-a350034.R1
-- H1 := ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ k : ℕ, a^[k] n = 1
-- Finite check: every trajectory from 1..100 reaches 1 within 50 steps.

namespace OMA.P_oeis_a350034_R1_H1

open OMA.S_oeis_a350034

def reach : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || reach f (a n)

theorem reach_spec : ∀ f n, reach f n = true → ∃ k : ℕ, a^[k] n = 1
  | 0, n, h => ⟨0, by simpa [reach] using h⟩
  | f + 1, n, h => by
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := reach_spec f (a n) h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem all : ∀ n < 101, reach 50 n = true ∨ n = 0 := by decide +kernel

theorem sol : ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ k : ℕ, a^[k] n = 1 := by
  intro n h1 h2
  rcases all n (by omega) with h | h
  · exact reach_spec 50 n h
  · omega

end OMA.P_oeis_a350034_R1_H1

theorem OMA.solution : OMA.R_oeis_a350034_R1.H1 := OMA.P_oeis_a350034_R1_H1.sol
