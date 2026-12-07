import OMAStatements.S_arxiv_2306_07911
import Mathlib

namespace OMA.P_arxiv_2306_07911
open Nat

theorem lemC (j : ℕ) : (j + 1)! * catalan j = (2 * j - 1)‼ * 2 ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hpos : 0 < j ! := Nat.factorial_pos j
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : (j + 1)! * catalan j * j ! = (2 * j)! := by
    have hc := succ_mul_catalan_eq_centralBinom j
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at this
    calc (j + 1)! * catalan j * j ! = ((j + 1) * catalan j) * j ! * j ! := by
          rw [Nat.factorial_succ]; ring
      _ = (2 * j)! := by rw [hc, Nat.centralBinom, this]
  have h2 : (2 * j - 1)‼ * 2 ^ j * j ! = (2 * j)! := by
    have e : 2 * j = (2 * j - 1) + 1 := by omega
    rw [mul_assoc, ← Nat.doubleFactorial_two_mul]
    conv_rhs => rw [e, Nat.factorial_eq_mul_doubleFactorial, ← e]
    ring
  rw [h1, h2]

theorem lemB (k : ℕ) (hk : 1 ≤ k) : ∀ m : ℕ,
    (4 * k + 2 * m - 3)‼ = (4 * k - 3)‼ * ∏ i ∈ Finset.range m, (4 * k - 1 + 2 * i) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    rw [show 4 * k + 2 * (m + 1) - 3 = (4 * k + 2 * m - 3) + 2 by omega,
      Nat.doubleFactorial_add_two]
    rw [show 4 * k + 2 * m - 3 + 2 = 4 * k - 1 + 2 * m by omega]
    ring

end OMA.P_arxiv_2306_07911

open OMA.S_arxiv_2306_07911 OMA.P_arxiv_2306_07911 Nat in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  unfold attachmentCount
  split_ifs with hk
  · subst hk
    have hm : 1 ≤ m := by omega
    have := lemC (m - 1)
    rw [show m - 1 + 1 = m by omega, show 2 * (m - 1) - 1 = 2 * m - 3 by omega] at this
    simp only [mul_zero, zero_add, Nat.factorial_zero, one_mul, Nat.zero_sub]
    rw [catalan_zero, Nat.div_one, this]
  · have hk1 : 1 ≤ k := by omega
    have hD := lemC (2 * k - 1)
    rw [show 2 * k - 1 + 1 = 2 * k by omega, show 2 * (2 * k - 1) - 1 = 4 * k - 3 by omega] at hD
    rw [hD, lemB k hk1 m]
    have hP : ∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)
        = 2 ^ m * ∏ i ∈ Finset.range m, (4 * k - 1 + 2 * i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hP]
    have hpos : 0 < (4 * k - 3)‼ * 2 ^ (2 * k - 1) :=
      Nat.mul_pos (Nat.doubleFactorial_pos _) (by positivity)
    symm
    apply Nat.div_eq_of_eq_mul_left hpos
    rw [show 2 * k + m - 1 = m + (2 * k - 1) by omega, pow_add]
    ring
