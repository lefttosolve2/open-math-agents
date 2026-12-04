import OMAStatements.S_arxiv_2609_09917
import Mathlib

namespace OMA.X_arxiv_2609_09917
open Finset

theorem negchoose (X j : ℕ) : Ring.choose (-((X + 1 : ℕ) : ℤ)) j = (-1) ^ j * ((X + j).choose j : ℤ) := by
  rw [Ring.choose_neg]
  have : ((X + 1 : ℕ) : ℤ) + (j : ℤ) - 1 = ((X + j : ℕ) : ℤ) := by push_cast; ring
  rw [this, Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]

theorem altB (S X : ℕ) :
    ∑ k ∈ range (S + 1), (-1 : ℤ) ^ k * ((S + X + 1).choose k : ℤ) * ((X + (S - k)).choose (S - k) : ℤ)
      = (-1) ^ S := by
  have hv := Ring.add_choose_eq (r := ((S + X + 1 : ℕ) : ℤ)) (s := -((X + 1 : ℕ) : ℤ)) S
    (Commute.all _ _)
  have hl : ((S + X + 1 : ℕ) : ℤ) + -((X + 1 : ℕ) : ℤ) = ((S : ℕ) : ℤ) := by push_cast; ring
  rw [hl, Ring.choose_natCast, Nat.choose_self, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  simp only [Ring.choose_natCast, negchoose] at hv
  push_cast at hv
  rw [Nat.succ_eq_add_one] at hv
  suffices h : ∑ k ∈ range (S + 1), (-1 : ℤ) ^ k * ((S + X + 1).choose k : ℤ) *
      ((X + (S - k)).choose (S - k) : ℤ) = (-1) ^ S * ∑ x ∈ range (S + 1),
        ((S + X + 1).choose x : ℤ) * ((-1) ^ (S - x) * ((X + (S - x)).choose (S - x) : ℤ)) by
    rw [h, ← hv, mul_one]
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ S := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hp : (-1 : ℤ) ^ S = (-1) ^ k * (-1) ^ (S - k) := by
    rw [← pow_add]; congr 1; omega
  rw [hp]
  have h1 : ((-1 : ℤ) ^ (S - k)) * ((-1) ^ (S - k)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  push_cast
  linear_combination (-(-1 : ℤ) ^ k * ((S + X + 1).choose k : ℤ) * ((X + (S - k)).choose (S - k) : ℤ)) * h1

theorem genF (S X c : ℕ) :
    ∑ k ∈ range (S + 1), ((c + k).choose k : ℤ) * ((X + (S - k)).choose (S - k) : ℤ) * (-1) ^ k *
      ((S + X + c + 1).choose (c + k) : ℤ) = ((S + X + c + 1).choose c : ℤ) * (-1) ^ S := by
  rw [← altB S X, mul_sum]
  apply sum_congr rfl
  intro k _
  have h := Nat.choose_mul (n := S + X + c + 1) (k := c + k) (s := c) (by omega)
  have h2 : (c + k).choose c = (c + k).choose k := Nat.choose_symm_add
  have h3 : S + X + c + 1 - c = S + X + 1 := by omega
  have h4 : c + k - c = k := by omega
  rw [h2, h3, h4] at h
  have h' : ((S + X + c + 1).choose (c + k) : ℤ) * ((c + k).choose k : ℤ) =
      ((S + X + c + 1).choose c : ℤ) * ((S + X + 1).choose k : ℤ) := by exact_mod_cast h
  linear_combination ((X + (S - k)).choose (S - k) : ℤ) * (-1) ^ k * h'

end OMA.X_arxiv_2609_09917

open OMA.X_arxiv_2609_09917 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09917.main := by
  intro a b ha hb
  have hL := genF 2 (2 * a) (2 * b - 1)
  have hR := genF (2 * a) 2 (2 * b - 1)
  have e1 : 2 + 2 * a + (2 * b - 1) + 1 = 2 * a + 2 * b + 2 := by omega
  have e2 : 2 * a + 2 + (2 * b - 1) + 1 = 2 * a + 2 * b + 2 := by omega
  rw [e1] at hL; rw [e2] at hR
  have hk : ∀ k, 2 * b + k - 1 = (2 * b - 1) + k := fun k => by omega
  simp only [hk]
  rw [show (3 : ℕ) = 2 + 1 from rfl, hL, hR]
  simp [pow_mul]
