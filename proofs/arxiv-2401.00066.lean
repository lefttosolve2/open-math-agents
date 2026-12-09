import OMAStatements.S_arxiv_2401_00066
import Mathlib

-- Problem: arxiv-2401.00066
-- Upstream: https://arxiv.org/abs/2401.00066
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux240100066
open Finset

theorem S_eq (e : ℕ) : ∀ n : ℕ,
    ∑ j ∈ range (n+1), e ^ j * Nat.stirlingFirst n j = e.ascFactorial n := by
  intro n
  induction n with
  | zero => simp [Nat.stirlingFirst_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.stirlingFirst_succ_zero, mul_zero, add_zero]
    simp only [Nat.stirlingFirst_succ_succ, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ range (n+1), e ^ (i+1) * (n * Nat.stirlingFirst n (i+1))
        = n * ∑ j ∈ range (n+1), e ^ j * Nat.stirlingFirst n j := by
      rw [Finset.sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (show n < n+1 by omega),
        Finset.mul_sum, Finset.sum_range_succ' (fun j => n * (e ^ j * Nat.stirlingFirst n j))]
      have h0 : n * (e ^ 0 * Nat.stirlingFirst n 0) = 0 := by
        cases n <;> simp [Nat.stirlingFirst_succ_zero]
      rw [h0]; simp only [mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro i _; ring
    have h2 : ∑ i ∈ range (n+1), e ^ (i+1) * Nat.stirlingFirst n i
        = e * ∑ j ∈ range (n+1), e ^ j * Nat.stirlingFirst n j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, h2, ih, Nat.ascFactorial_succ]; ring

theorem asc_succ (e : ℕ) : ∀ m : ℕ, e.ascFactorial (m+1) = e * (e+1).ascFactorial m := by
  intro m
  induction m with
  | zero => simp [Nat.ascFactorial_succ]
  | succ m ih => rw [Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ]; ring

end OMA.Aux240100066

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066.main := by
  intro b e hb he
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  have hS := OMA.Aux240100066.S_eq e (m+1)
  rw [Finset.sum_range_succ', Nat.stirlingFirst_succ_zero, mul_zero, add_zero] at hS
  have key : e * ∑ k ∈ Finset.range (m+1), e ^ k * Nat.stirlingFirst (m+1) (k+1)
      = e * ((e+1).ascFactorial m) := by
    rw [Finset.mul_sum]
    have : ∑ i ∈ Finset.range (m+1), e * (e ^ i * Nat.stirlingFirst (m+1) (i+1))
        = ∑ i ∈ Finset.range (m+1), e ^ (i+1) * Nat.stirlingFirst (m+1) (i+1) := by
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this, hS, OMA.Aux240100066.asc_succ]
  have := Nat.eq_of_mul_eq_mul_left he key
  rw [this, Nat.ascFactorial_eq_factorial_mul_choose]
  rw [show m + 1 + e - 1 = m + e by omega, show e + m = m + e by ring, Nat.choose_symm_add, Nat.add_sub_cancel]
