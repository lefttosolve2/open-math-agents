import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step ERH.extended_riemann_hypothesis.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction ERH.extended_riemann_hypothesis.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @AscentSB
-- Two applications of ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, then the ranges are cut to [1, m]
-- because b vanishes above m.

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro b z m hb
  have hI : ∀ N : ℕ, Icc 1 N = Ioc 0 N := fun N => by ext; simp; omega
  -- cut a sum over Ioc 0 N down to Ioc 0 m when the summand vanishes above m
  have cut : ∀ (N : ℕ) (F : ℕ → ℂ), m ≤ N → (∀ x, m < x → F x = 0) →
      ∑ x ∈ Ioc 0 N, F x = ∑ x ∈ Ioc 0 m, F x := by
    intro N F hN hF
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [mem_Ioc] at hx ⊢
      omega
    · intro x hx hx'
      simp only [mem_Ioc, not_and, not_le] at hx hx'
      exact hF x (hx' hx.1)
  rw [mul_assoc, hI, hI, sum_Ioc_mul_eq_sum_sum]
  rw [cut (m ^ 2) _ (by nlinarith) (fun x hx => by rw [hb x hx, zero_mul])]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [mem_Ioc] at hx
  rw [sum_Ioc_mul_eq_sum_sum, mul_sum]
  have hmx : m ≤ m ^ 2 / x := by
    rw [Nat.le_div_iff_mul_le hx.1]
    nlinarith
  rw [cut (m ^ 2 / x) _ hmx (fun y hy => by rw [hb y hy, zero_mul, mul_zero])]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hI, Nat.div_div_eq_div_mul, mul_assoc]
