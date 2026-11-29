import OMAStatements.S_oeis_a308471
import Mathlib

/-!
Disproof of the conjecture recorded in OEIS A308471 (Forgues: the sequence consists of 4
and A051451). The number 24 is a term (its ratio A057660(24)/(24*23+1) = 301/553 is below
the ratio of every smaller positive number, checked by `decide +kernel` after cross
multiplying), but 24 is neither 4 nor lcm(1..k): for k >= 5 the lcm is divisible by 5, and
for k <= 4 the values are 1, 2, 6, 12.
-/

namespace OMA.A308471Disproof

open OMA.S_oeis_a308471

theorem cross : ∀ m < 24, 0 < m →
    A057660 24 * (m * (m - 1) + 1) < A057660 m * (24 * (24 - 1) + 1) := by
  decide +kernel

theorem denom (m : ℕ) (hm : 0 < m) :
    (m : ℚ) * ((m : ℚ) - 1) + 1 = ((m * (m - 1) + 1 : ℕ) : ℚ) := by
  push_cast [Nat.cast_sub (show 1 ≤ m by omega)]
  ring

theorem term24 : IsTerm 24 := by
  refine ⟨by norm_num, fun m hm hlt => ?_⟩
  unfold ratio
  rw [denom m hm, denom 24 (by norm_num)]
  have hpos : ∀ k : ℕ, (0 : ℚ) < ((k * (k - 1) + 1 : ℕ) : ℚ) := fun k => by positivity
  rw [div_lt_div_iff₀ (hpos 24) (hpos m)]
  exact_mod_cast cross m hlt hm

theorem not_lcm (k : ℕ) : 24 ≠ A051451 k := by
  intro h
  by_cases hk : 5 ≤ k
  · have h5 : 5 ∣ A051451 k := by
      unfold A051451
      exact Finset.dvd_lcm (s := Finset.Icc 1 k) (f := id) (Finset.mem_Icc.mpr ⟨by norm_num, hk⟩)
    rw [← h] at h5
    omega
  · interval_cases k <;> revert h <;> decide

end OMA.A308471Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308471.main) := by
  intro h
  rcases (h 24).mp OMA.A308471Disproof.term24 with h4 | ⟨k, -, hk⟩
  · omega
  · exact OMA.A308471Disproof.not_lcm k hk
