import OMAReductions.R_oeis_a078720_R1
import Mathlib.Tactic
-- Step oeis-a078720.R1.H1: hypothesis H1 of reduction oeis-a078720.R1
-- Credit: @ehsanmok
-- Every 1 <= n < 1000 reaches 1 within 200 Collatz steps (the longest is 178), checked by
-- decide +kernel.

namespace OMA.Aoeis_a078720H1

open OMA.S_oeis_a078720

def reach : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || reach k (f n)

theorem reach_sound (k n : ℕ) (h : reach k n = true) : ∃ t : ℕ, Nat.iterate f t n = 1 := by
  induction k generalizing n with
  | zero =>
    simp only [reach, beq_iff_eq] at h
    exact ⟨0, h⟩
  | succ k ih =>
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem check : (List.range 999).all (fun i => reach 200 (i + 1)) = true := by decide +kernel

end OMA.Aoeis_a078720H1

open OMA.Aoeis_a078720H1

theorem OMA.solution : OMA.R_oeis_a078720_R1.H1 := by
  intro n h1 h1000
  have h := List.all_eq_true.mp check (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega] at h
  exact reach_sound _ _ h
