import OMAReductions.R_oeis_a214922_R1
import Mathlib

/-! 23 is not x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3: the variables are bounded by 4, 4, 2, 2. -/

theorem A214922TwentyThree :
    ({23} : Set ℕ) ⊆ {n : ℕ | ¬ ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3} := by
  intro n hn
  rw [Set.mem_singleton_iff] at hn
  subst hn
  rintro ⟨x, y, z, w, h⟩
  have hx : x ≤ 4 := by nlinarith [Nat.zero_le (y ^ 2), Nat.zero_le (z ^ 3), Nat.zero_le (w ^ 3)]
  have hy : y ≤ 4 := by nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (z ^ 3), Nat.zero_le (w ^ 3)]
  have hz : z ≤ 2 := by
    by_contra hc
    have h3 : 3 ≤ z := by omega
    have : 27 ≤ z ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ z ^ 3 := Nat.pow_le_pow_left h3 3
    omega
  have hw : w ≤ 2 := by
    by_contra hc
    have h3 : 3 ≤ w := by omega
    have : 27 ≤ w ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ w ^ 3 := Nat.pow_le_pow_left h3 3
    omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega

theorem OMA.solution : OMA.R_oeis_a214922_R1.H2 := A214922TwentyThree
