import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1

import Mathlib.NumberTheory.Chebyshev

/-! Kummer's theorem splits the binomial coefficient into the contribution
of carries at places p^i ≤ a and the jump of lcm(1,...,a). The open
estimate is an upper bound on the first factor, with no primality tests
or prime-power enumeration in the target interval. -/

namespace OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ a h : ℕ, 0 < a → h ≤ a →
    (a+h).choose h * Nat.lcmUpto a =
      (∏ p ∈ a.primesLE, p ^ ((Icc 1 (Nat.log p a)).filter fun i =>
        p^i ≤ h % p^i + a % p^i).card) * Nat.lcmUpto (a+h)

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    let a := n^2
    let h := 2*n
    (n+1)^Nat.log 2 ((n+1)^2) *
      (∏ p ∈ a.primesLE, p ^ ((Icc 1 (Nat.log p a)).filter fun i =>
        p^i ≤ h % p^i + a % p^i).card) < (a+h).choose h

lemma jump (a h : ℕ) :
    ∑ k ∈ Icc (a+1) (a+h), ArithmeticFunction.vonMangoldt k =
      Real.log (Nat.lcmUpto (a+h)) - Real.log (Nat.lcmUpto a) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto,
    Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    Nat.floor_natCast, eq_sub_iff_add_eq, add_comm]
  simp only [← Ico_add_one_right_eq_Icc]
  exact sum_Ico_consecutive _ (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro splitCarry low n hn
  let a := n^2
  let h := 2*n
  let P := ∏ p ∈ a.primesLE, p ^ ((Icc 1 (Nat.log p a)).filter fun i =>
    p^i ≤ h % p^i + a % p^i).card
  have eq : (a+h).choose h * Nat.lcmUpto a = P * Nat.lcmUpto (a+h) :=
    splitCarry a h (by unfold a; positivity) (by unfold a h; nlinarith)
  have bound : (n+1)^Nat.log 2 ((n+1)^2) * P < (a+h).choose h := low n hn
  have hb := Nat.mul_lt_mul_of_pos_right bound (Nat.lcmUpto_pos a)
  rw [eq, mul_comm _ P, mul_assoc] at hb
  have lt := Nat.lt_of_mul_lt_mul_left hb
  rw [jump, lt_sub_iff_add_lt, ← Real.log_pow, ← Real.log_mul (by positivity)
    (by exact_mod_cast Nat.lcmUpto_ne_zero a)]
  apply Real.log_lt_log
  · have := Nat.lcmUpto_pos a
    change 0 < ((n+1 : ℕ) : ℝ)^Nat.log 2 ((n+1)^2) * (Nat.lcmUpto a : ℝ)
    positivity
  · exact_mod_cast lt

end OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1_H2_R1
