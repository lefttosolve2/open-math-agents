import OMAStatements.S_arxiv_2212_12451
import Mathlib

namespace OMA.P_arxiv_2212_12451

theorem anti_pow_left {R : Type} [Ring R] (a b : R) (h : a * b = -(b * a)) (m : ℕ) :
    a ^ m * b = (-1) ^ m * (b * a ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, h, mul_neg, ← mul_assoc, ih, pow_succ]
    simp only [mul_neg_one, neg_mul, mul_assoc]

theorem anti_pow {R : Type} [Ring R] (a b : R) (h : a * b = -(b * a)) (m : ℕ) :
    ∀ n : ℕ, a ^ m * b ^ n = (-1) ^ (m * n) * (b ^ n * a ^ m)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ b n, ← mul_assoc, anti_pow a b h m n, mul_assoc, mul_assoc, anti_pow_left a b h m,
      mul_add, mul_one, pow_add]
    rcases neg_one_pow_eq_or R m with h1 | h1 <;> rw [h1] <;> simp [mul_assoc]

end OMA.P_arxiv_2212_12451

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R _ n M hM k hk
  have hx : ∀ i j, i ≠ j → M i ^ k * M j ^ k = -(M j ^ k * M i ^ k) := by
    intro i j hij
    rw [OMA.P_arxiv_2212_12451.anti_pow (M i) (M j) (hM i j hij) k k, Odd.neg_one_pow (hk.mul hk), neg_one_mul]
  have key : ∀ s : Finset (Fin n), (∑ i ∈ s, M i ^ k) ^ 2 = ∑ i ∈ s, (M i ^ 2) ^ k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      have hc : M a ^ k * (∑ i ∈ s, M i ^ k) + (∑ i ∈ s, M i ^ k) * M a ^ k = 0 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro j hj
        have hne : a ≠ j := fun h => ha (h ▸ hj)
        rw [hx a j hne, neg_add_cancel]
      have hsq : (M a ^ 2) ^ k = M a ^ k * M a ^ k := by
        rw [← pow_mul, ← pow_add, two_mul]
      have e : ∀ x y : R, (x + y) ^ 2 = x * x + (x * y + y * x) + y ^ 2 := by
        intro x y; noncomm_ring
      rw [hsq, e, hc, add_zero]
  exact (key Finset.univ).symm
