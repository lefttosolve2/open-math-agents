import OMAStatements.S_arxiv_2609_09917
import Mathlib

-- Proof against a statement another account has sent (pull request 149160); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_09917.main)`.

namespace OMA.S_arxiv_2609_09917
open Finset Polynomial


theorem key_sum (a : ℕ) : ∑ k ∈ range (2 * a + 1),
    (-1 : ℚ) ^ k * ((2 * a + 3).choose k : ℚ) * ((2 * a + 2 - k : ℕ).choose 2 : ℚ) = 1 := by
  set c : ℚ := 2 * a + 2 with hc
  set P : ℚ[X] := C (1 / 2 : ℚ) * X ^ 2 + C (-(2 * c - 1) / 2) * X + C (c * (c - 1) / 2) with hP
  have hdeg : P.natDegree < 2 * a + 3 := lt_of_le_of_lt natDegree_quadratic_le (by omega)
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h0
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply] at h0
  rw [show 2 * a + 3 + 1 = 2 * a + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
    sum_range_succ] at h0
  have hev : ∀ t : ℚ, P.eval t = (c - t) * (c - 1 - t) / 2 := by
    intro t; simp only [hP, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
  simp only [hev, zsmul_eq_mul] at h0
  have hterm : ∀ k ∈ range (2 * a + 1),
      ((((-1 : ℤ) ^ (2 * a + 3 - k) * ((2 * a + 3).choose k : ℤ) : ℤ) : ℚ) *
        ((c - (k : ℚ)) * (c - 1 - (k : ℚ)) / 2)) =
      -((-1 : ℚ) ^ k * ((2 * a + 3).choose k : ℚ) * ((2 * a + 2 - k : ℕ).choose 2 : ℚ)) := by
    intro k hk
    rw [mem_range] at hk
    rw [Nat.cast_choose_two, Nat.cast_sub (by omega)]
    have hpow : ((-1 : ℤ) ^ (2 * a + 3 - k) : ℚ) = -(-1 : ℚ) ^ k := by
      push_cast
      have : (-1 : ℚ) ^ (2 * a + 3 - k) * (-1) ^ k = -1 := by
        rw [← pow_add, show 2 * a + 3 - k + k = 2 * (a + 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      have h1 : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc (-1 : ℚ) ^ (2 * a + 3 - k) = (-1 : ℚ) ^ (2 * a + 3 - k) * ((-1 : ℚ) ^ k) ^ 2 := by
            rw [h1, mul_one]
        _ = ((-1 : ℚ) ^ (2 * a + 3 - k) * (-1) ^ k) * (-1) ^ k := by ring
        _ = -(-1 : ℚ) ^ k := by rw [this]; ring
    push_cast at hpow ⊢
    rw [hpow, hc]
    push_cast
    ring
  rw [sum_congr rfl hterm, sum_neg_distrib] at h0
  have e1 : ((2 * a + 1 : ℕ) : ℚ) = c - 1 := by rw [hc]; push_cast; ring
  have e2 : ((2 * a + 2 : ℕ) : ℚ) = c := by rw [hc]; push_cast; ring
  have e3 : ((2 * a + 3 : ℕ) : ℚ) = c + 1 := by rw [hc]; push_cast; ring
  rw [e1, e2, e3, show 2 * a + 3 - (2 * a + 1) = 2 by omega, show 2 * a + 3 - (2 * a + 2) = 1 by omega,
    Nat.sub_self] at h0
  have t1 : (c - (c - 1)) * (c - 1 - (c - 1)) / 2 = 0 := by ring
  have t2 : (c - c) * (c - 1 - c) / 2 = 0 := by ring
  have t3 : (c - (c + 1)) * (c - 1 - (c + 1)) / 2 = 1 := by ring
  rw [t1, t2, t3] at h0
  simp only [mul_zero, add_zero, pow_zero, Nat.choose_self, one_mul, Nat.cast_one, Int.cast_one,
    mul_one] at h0
  linarith

theorem F1 (a b k : ℕ) (hb : 0 < b) (hk : k ≤ 2 * a + 3) :
    (2 * b + k - 1).choose k * (2 * a + 2 * b + 2).choose (2 * b + k - 1) =
      (2 * a + 2 * b + 2).choose (2 * b - 1) * (2 * a + 3).choose k := by
  have h1 := Nat.choose_mul (n := 2 * a + 2 * b + 2) (k := 2 * b + k - 1) (s := 2 * b - 1)
    (by omega)
  rw [show 2 * a + 2 * b + 2 - (2 * b - 1) = 2 * a + 3 by omega,
    show 2 * b + k - 1 - (2 * b - 1) = k by omega] at h1
  have h2 : (2 * b + k - 1).choose k = (2 * b + k - 1).choose (2 * b - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [h2, mul_comm, h1]

theorem F1q (a b k : ℕ) (hb : 0 < b) (hk : k ≤ 2 * a + 3) (W : ℚ) :
    ((2 * b + k - 1).choose k : ℚ) * W * (-1 : ℚ) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℚ) =
      ((2 * a + 2 * b + 2).choose (2 * b - 1) : ℚ) * ((-1 : ℚ) ^ k * ((2 * a + 3).choose k : ℚ) * W) := by
  have := congrArg (Nat.cast (R := ℚ)) (F1 a b k hb hk)
  push_cast at this
  linear_combination W * (-1 : ℚ) ^ k * this

theorem sol : ∀ (a b : ℕ), 0 < a → 0 < b →
    (∑ k ∈ range 3,
      ((2 * b + k - 1).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ)) =
    (∑ k ∈ range (2 * a + 1),
      ((2 * b + k - 1).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ)) := by
  intro a b ha hb
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hL : ∀ k ∈ range 3,
      ((2 * b + k - 1).choose k : ℚ) * ((2 * a + (2 - k)).choose (2 - k) : ℚ) * (-1 : ℚ) ^ k *
        ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℚ) =
      ((2 * a + 2 * b + 2).choose (2 * b - 1) : ℚ) *
        ((-1 : ℚ) ^ k * ((2 * a + 3).choose k : ℚ) * ((2 * a + (2 - k)).choose (2 - k) : ℚ)) := by
    intro k hk
    rw [mem_range] at hk
    exact F1q a b k hb (by omega) _
  have hR : ∀ k ∈ range (2 * a + 1),
      ((2 * b + k - 1).choose k : ℚ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℚ) * (-1 : ℚ) ^ k *
        ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℚ) =
      ((2 * a + 2 * b + 2).choose (2 * b - 1) : ℚ) *
        ((-1 : ℚ) ^ k * ((2 * a + 3).choose k : ℚ) * ((2 * a + 2 - k : ℕ).choose 2 : ℚ)) := by
    intro k hk
    rw [mem_range] at hk
    have hs : (2 + (2 * a - k)).choose (2 * a - k) = (2 * a + 2 - k).choose 2 := by
      rw [show 2 + (2 * a - k) = 2 * a + 2 - k by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    rw [hs]
    exact F1q a b k hb (by omega) _
  rw [sum_congr rfl hL, sum_congr rfl hR, ← mul_sum, ← mul_sum, key_sum]
  congr 1
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast
  ring

end OMA.S_arxiv_2609_09917

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09917.main := OMA.S_arxiv_2609_09917.sol
