import OMAStatements.S_mo_213076

/-!
Both sides are compared as polynomial functions on `ℂ`. The factor `(1 + x) ^ (n - k)` is expanded by
the binomial theorem, and `((1 + i x) ^ k + (1 - i x) ^ k) / 2` keeps the even-degree terms of the
binomial expansion, with `i ^ (2 j) = (-1) ^ j`.
-/

namespace MO213076

theorem sum_range_two_mul (f : ℕ → ℂ) (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), f j = ∑ i ∈ Finset.range K, (f (2 * i) + f (2 * i + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem even_part (k : ℕ) (x : ℂ) :
    1 / 2 * ((1 + Complex.I * x) ^ k + (1 - Complex.I * x) ^ k)
      = ∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * x ^ (2 * i) := by
  have e1 : (1 + Complex.I * x) ^ k
      = ∑ j ∈ Finset.range (k + 1), (Complex.I * x) ^ j * (k.choose j : ℂ) := by
    rw [add_comm, add_pow]
    simp
  have e2 : (1 - Complex.I * x) ^ k
      = ∑ j ∈ Finset.range (k + 1), (-(Complex.I * x)) ^ j * (k.choose j : ℂ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    simp
  rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hext : ∑ j ∈ Finset.range (k + 1), 1 / 2 * ((Complex.I * x) ^ j * (k.choose j : ℂ)
        + (-(Complex.I * x)) ^ j * (k.choose j : ℂ))
      = ∑ j ∈ Finset.range (2 * (k + 1)), 1 / 2 * ((Complex.I * x) ^ j * (k.choose j : ℂ)
        + (-(Complex.I * x)) ^ j * (k.choose j : ℂ)) := by
    apply Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ 2 * (k + 1)))
    intro j _ hj
    have hjk : k < j := by
      rw [Finset.mem_range] at hj
      omega
    rw [Nat.choose_eq_zero_of_lt hjk]
    simp
  rw [hext, sum_range_two_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have p1 : (Complex.I * x) ^ (2 * i) = (-1) ^ i * x ^ (2 * i) := by
    rw [mul_pow, pow_mul, Complex.I_sq]
  have p2 : (-(Complex.I * x)) ^ (2 * i) = (-1) ^ i * x ^ (2 * i) := by
    rw [pow_mul, neg_sq, ← pow_mul, p1]
  have p3 : (-(Complex.I * x)) ^ (2 * i + 1) = -((Complex.I * x) ^ (2 * i + 1)) := by
    rw [pow_succ, pow_succ, p2, p1]
    ring
  rw [p3, p2, p1]
  ring

end MO213076

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n hkn
  apply Polynomial.funext
  intro x
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_sub, eval_one]
  rw [MO213076.even_part]
  have hB : (1 + x) ^ (n - k)
      = ∑ r ∈ Finset.range (n - k + 1), ((n - k).choose r : ℂ) * x ^ r := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [mul_comm]
  rw [hB, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  ring
