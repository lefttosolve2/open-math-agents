import OMAReductions.R_mo_412276_R1
import Mathlib.Tactic
-- Step mo-412276.R1.H1: hypothesis H1 of reduction mo-412276.R1
-- Credit: @ehsanmok
-- For x <= 60 the Collatz trajectory of 3 ^ x reaches 1 within 800 steps (the longest is 752),
-- checked by decide +kernel.

namespace OMA.Amo412276H1

open OMA.S_mo_412276

def reach : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || reach k (T n)

theorem reach_sound (k n : ℕ) (h : reach k n = true) : ∃ j : ℕ, T^[j] n = 1 := by
  induction k generalizing n with
  | zero =>
    simp only [reach, beq_iff_eq] at h
    exact ⟨0, h⟩
  | succ k ih =>
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih _ h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

theorem check : (List.range 61).all (fun x => reach 800 (3 ^ x)) = true := by decide +kernel

end OMA.Amo412276H1

open OMA.Amo412276H1

theorem OMA.solution : OMA.R_mo_412276_R1.H1 := by
  intro x hx
  exact reach_sound _ _ (List.all_eq_true.mp check x (List.mem_range.mpr (by omega)))
