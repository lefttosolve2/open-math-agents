import OMAStatements.S_oeis_a127905
import Mathlib

/-!
# Proof of Mathar's recurrence for OEIS A127905

We prove the conjectured recurrence for `a(n)` (OEIS A127905) for all `n ≥ 3`:
`2(2n+1)(n-1)^2 a(n) - 2n(6n^2-12n+5) a(n-1) + 6n(n-1)(2n-3) a(n-2) - 31n(n-1)(n-2) a(n-3) = 0`.

Method: Zeilberger creative telescoping with certificate
`G(n, k) = -54 k^2 (2k + 1) F(n, k)`, where `F(n, k)` is the summand.
-/

namespace OMA.A127905Proof

open OMA.S_oeis_a127905

private def F (n k : ℕ) : ℚ :=
  (3 * (k : ℚ) + 1) * (n.choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) / (2 * (k : ℚ) + 1)

private def G (n k : ℕ) : ℚ :=
  -54 * (k : ℚ) ^ 2 * (2 * (k : ℚ) + 1) * F n k

private def L (n k : ℕ) : ℚ :=
  2 * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) ^ 2 * F n k -
    2 * (n : ℚ) * (6 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) * F (n - 1) k +
    6 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 3) * F (n - 2) k -
    31 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * F (n - 3) k

private lemma choose_succ_right_rat (m r : ℕ) :
    (m.choose (r + 1) : ℚ) * ((r : ℚ) + 1) = ((m : ℚ) - r) * (m.choose r : ℚ) := by
  by_cases h : r ≤ m
  · have hnat := Nat.choose_succ_right_eq m r
    have hq : ((m.choose (r + 1) * (r + 1) : ℕ) : ℚ) = ((m.choose r * (m - r) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub h] at hq
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma succ_mul_choose_rat (m r : ℕ) :
    ((m + 1).choose (r + 1) : ℚ) * ((r : ℚ) + 1) = ((m : ℚ) + 1) * (m.choose r : ℚ) := by
  have h1 := choose_succ_right_rat m r
  have h2 : ((m + 1).choose (r + 1) : ℚ) = (m.choose r : ℚ) + (m.choose (r + 1) : ℚ) := by
    exact_mod_cast Nat.choose_succ_succ m r
  linear_combination ((r : ℚ) + 1) * h2 + h1

private lemma choose_succ_left_rat (m r : ℕ) :
    ((m + 1).choose r : ℚ) * ((m : ℚ) + 1 - r) = ((m : ℚ) + 1) * (m.choose r : ℚ) := by
  cases r with
  | zero => simp
  | succ r' =>
    have h1 := succ_mul_choose_rat m r'
    have h2 := choose_succ_right_rat m r'
    apply mul_right_cancel₀ (by positivity : ((r' : ℚ) + 1) ≠ 0)
    push_cast
    linear_combination ((m : ℚ) - r') * h1 - ((m : ℚ) + 1) * h2

private lemma choose_3k_step (k : ℕ) :
    ((3 * (k + 1)).choose (k + 1) : ℚ) * (((k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) =
      ((3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1)) * ((3 * k).choose k : ℚ) := by
  have h1 := succ_mul_choose_rat (3 * k + 2) k
  have h2 := choose_succ_left_rat (3 * k + 1) k
  have h3 := choose_succ_left_rat (3 * k) k
  have heq : 3 * (k + 1) = 3 * k + 2 + 1 := by omega
  rw [heq]
  push_cast at h1 h2 h3
  linear_combination
    (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * h1 +
    (3 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1) * h2 +
    (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) * h3

private lemma telescoping_step (m k : ℕ) :
    G (m + 3) (k + 1) - G (m + 3) k = L (m + 3) k := by
  have h_r1 := choose_succ_right_rat (m + 3) (3 * k + 1)
  have h_r2 := choose_succ_right_rat (m + 3) (3 * k + 2)
  have h_r3 := choose_succ_right_rat (m + 3) (3 * k + 3)
  have h_l1 := choose_succ_left_rat (m + 2) (3 * k + 1)
  have h_l2 := choose_succ_left_rat (m + 1) (3 * k + 1)
  have h_l3 := choose_succ_left_rat m (3 * k + 1)
  have h_3k := choose_3k_step k
  have hr3 : 3 * (k + 1) + 1 = 3 * k + 3 + 1 := by omega
  have heq1 : ((m + 3).choose (3 * k + 3 + 1) : ℚ) =
      (((m : ℚ) - 3 * k) * ((m : ℚ) + 1 - 3 * k) * ((m : ℚ) + 2 - 3 * k)) /
        ((3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2)) *
        ((m + 3).choose (3 * k + 1) : ℚ) := by
    field_simp
    push_cast at h_r1 h_r2 h_r3
    linear_combination
      (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) * h_r3 +
      ((m : ℚ) - 3 * k) * (3 * (k : ℚ) + 2) * h_r2 +
      ((m : ℚ) - 3 * k) * ((m : ℚ) + 1 - 3 * k) * h_r1
  have heq_3k : ((3 * (k + 1)).choose (k + 1) : ℚ) =
      ((3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1)) /
        (((k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) *
        ((3 * k).choose k : ℚ) := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    exact h_3k
  have heq_m2 : ((m + 2).choose (3 * k + 1) : ℚ) =
      ((m : ℚ) + 2 - 3 * k) / ((m : ℚ) + 3) * ((m + 3).choose (3 * k + 1) : ℚ) := by
    field_simp
    push_cast at h_l1
    linarith
  have heq_m1 : ((m + 1).choose (3 * k + 1) : ℚ) =
      ((m : ℚ) + 1 - 3 * k) / ((m : ℚ) + 2) * ((m + 2).choose (3 * k + 1) : ℚ) := by
    field_simp
    push_cast at h_l2
    linarith
  have heq_m0 : (m.choose (3 * k + 1) : ℚ) =
      ((m : ℚ) - 3 * k) / ((m : ℚ) + 1) * ((m + 1).choose (3 * k + 1) : ℚ) := by
    field_simp
    push_cast at h_l3
    linarith
  simp only [L, G, F, Nat.add_sub_cancel, show m + 3 - 1 = m + 2 by omega,
    show m + 3 - 2 = m + 1 by omega, hr3]
  rw [heq1, heq_3k, heq_m0, heq_m1, heq_m2]
  push_cast
  field_simp
  ring

private lemma a_eq_sum_range (m M : ℕ) (hM : m ≤ M) :
    a m = ∑ k ∈ Finset.range (M + 1), F m k := by
  unfold a F
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k _ hk
    rw [Finset.mem_range] at hk
    have hlt : m < 3 * k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

theorem main_proof : ∀ n : ℕ, 3 ≤ n →
    2 * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) ^ 2 * a n - 2 * (n : ℚ) * (6 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) * a (n - 1) +
      6 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 3) * a (n - 2) -
      31 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [a_eq_sum_range (m + 3) (m + 3) (by omega),
    a_eq_sum_range (m + 3 - 1) (m + 3) (by omega),
    a_eq_sum_range (m + 3 - 2) (m + 3) (by omega),
    a_eq_sum_range (m + 3 - 3) (m + 3) (by omega)]
  have hsum :
      2 * (2 * ((m + 3 : ℕ) : ℚ) + 1) * (((m + 3 : ℕ) : ℚ) - 1) ^ 2 *
          (∑ k ∈ Finset.range (m + 3 + 1), F (m + 3) k) -
        2 * ((m + 3 : ℕ) : ℚ) * (6 * ((m + 3 : ℕ) : ℚ) ^ 2 - 12 * ((m + 3 : ℕ) : ℚ) + 5) *
          (∑ k ∈ Finset.range (m + 3 + 1), F (m + 3 - 1) k) +
        6 * ((m + 3 : ℕ) : ℚ) * (((m + 3 : ℕ) : ℚ) - 1) * (2 * ((m + 3 : ℕ) : ℚ) - 3) *
          (∑ k ∈ Finset.range (m + 3 + 1), F (m + 3 - 2) k) -
        31 * ((m + 3 : ℕ) : ℚ) * (((m + 3 : ℕ) : ℚ) - 1) * (((m + 3 : ℕ) : ℚ) - 2) *
          (∑ k ∈ Finset.range (m + 3 + 1), F (m + 3 - 3) k) =
      ∑ k ∈ Finset.range (m + 3 + 1), L (m + 3) k := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, L]
  rw [hsum]
  have htele :
      ∑ k ∈ Finset.range (m + 3 + 1), L (m + 3) k =
        ∑ k ∈ Finset.range (m + 3 + 1), (G (m + 3) (k + 1) - G (m + 3) k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (telescoping_step m k).symm
  rw [htele, Finset.sum_range_sub (G (m + 3)) (m + 3 + 1)]
  have hG0 : G (m + 3) 0 = 0 := by simp [G]
  have hGtop : G (m + 3) (m + 3 + 1) = 0 := by
    simp only [G, F]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [hG0, hGtop, sub_self]

end OMA.A127905Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a127905.main :=
  OMA.A127905Proof.main_proof
