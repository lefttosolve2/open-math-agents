import OMAStatements.S_arxiv_2401_00066
import Mathlib

namespace OMA_Helpers

open Finset

theorem sf_zero (n : ℕ) : ∀ k, n < k → Nat.stirlingFirst n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [Nat.stirlingFirst]
  | succ n ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.stirlingFirst, ih (j+1) (by omega), ih j (by omega)]
    simp

theorem G (e : ℕ) : ∀ n : ℕ, ∑ k ∈ range (n+1), e ^ k * Nat.stirlingFirst n k = e.ascFactorial n := by
  intro n
  induction n with
  | zero => simp [Nat.stirlingFirst_zero]
  | succ n ih =>
    rw [sum_range_succ']
    have h1 : ∀ k ∈ range (n+1), e ^ (k+1) * Nat.stirlingFirst (n+1) (k+1)
        = e * (e ^ k * Nat.stirlingFirst n k) + n * (e ^ (k+1) * Nat.stirlingFirst n (k+1)) := by
      intro k _
      rw [Nat.stirlingFirst]
      ring
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum, ih]
    have h2 : ∑ k ∈ range (n+1), e ^ (k+1) * Nat.stirlingFirst n (k+1) + e ^ 0 * Nat.stirlingFirst n 0
        = ∑ k ∈ range (n+1+1), e ^ k * Nat.stirlingFirst n k := by
      rw [sum_range_succ' _ (n+1)]
    have h3 : n * Nat.stirlingFirst n 0 = 0 := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.stirlingFirst]
    have h4 : ∑ k ∈ range (n+1+1), e ^ k * Nat.stirlingFirst n k
        = ∑ k ∈ range (n+1), e ^ k * Nat.stirlingFirst n k := by
      rw [sum_range_succ, sf_zero n (n+1) (by omega)]
      simp
    rw [h4, ih] at h2
    have h5 : n * ∑ k ∈ range (n+1), e ^ (k+1) * Nat.stirlingFirst n (k+1) = n * e.ascFactorial n := by
      have := congrArg (fun x => n * x) h2
      simp only [mul_add] at this
      rw [pow_zero, one_mul, h3, add_zero] at this
      exact this
    rw [h5, Nat.ascFactorial_succ]
    simp
    ring

theorem sol (b e : ℕ) (hb : 0 < b) (he : 0 < e) :
    (b - 1).factorial * (b + e - 1).choose e =
      ∑ k ∈ range b, e ^ k * Nat.stirlingFirst b (k + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  have hG := G (m+1) (n+1)
  rw [sum_range_succ', Nat.stirlingFirst_succ_zero] at hG
  have hS : (m+1) * ∑ k ∈ range (n+1), (m+1) ^ k * Nat.stirlingFirst (n+1) (k+1)
      = (m+1).ascFactorial (n+1) := by
    rw [← hG, mul_sum]
    simp only [mul_zero, add_zero]
    refine sum_congr rfl (fun k _ => ?_)
    ring
  rw [Nat.ascFactorial_eq_factorial_mul_choose'] at hS
  have e1 : m + 1 + (n + 1) - 1 = n + (m + 1) := by omega
  have e2 : n + 1 + (m + 1) - 1 = n + (m + 1) := by omega
  rw [e1] at hS
  rw [e2, Nat.add_sub_cancel]
  have hc := Nat.choose_succ_right_eq (n + (m+1)) n
  have hs : Nat.choose (n + (m+1)) n = Nat.choose (n + (m+1)) (m+1) := Nat.choose_symm_add
  have hsub : n + (m+1) - n = m + 1 := by omega
  rw [hsub, hs] at hc
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) ?_
  rw [hS, Nat.factorial_succ]
  show (m+1) * (n.factorial * Nat.choose (n + (m+1)) (m+1)) = _
  calc (m+1) * (n.factorial * Nat.choose (n + (m+1)) (m+1))
      = n.factorial * (Nat.choose (n + (m+1)) (m+1) * (m+1)) := by ring
    _ = n.factorial * (Nat.choose (n + (m+1)) (n+1) * (n+1)) := by rw [hc]
    _ = _ := by ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066.main := by
  intro b e hb he
  exact OMA_Helpers.sol b e hb he
