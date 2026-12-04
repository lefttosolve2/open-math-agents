import OMAStatements.S_mo_271525
open OMA.S_mo_271525
open Polynomial

lemma mo271525_tree_product (p : ℕ → ℝ) (s n : ℕ) :
    tree p s n = ∏ i ∈ Finset.range (2^n), (C (p (s+i)) * X + C (1-p (s+i))) := by
  induction n generalizing s with
  | zero => simp [tree]
  | succ n ih =>
    rw [tree, ih, ih, pow_succ, mul_two, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma mo271525_coefficient (p : ℕ → ℝ) (s : Finset ℕ) (k : ℕ) :
    (∏ i ∈ s, (C (p i) * X + C (1-p i))).coeff k =
      ∑ t ∈ s.powerset, if k = t.card then
        (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1-p i) else 0 := by
  classical
  rw [Finset.prod_add, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod,
    Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k = t.card <;> simp [hk, eq_comm]

lemma mo271525_work_bound (A n : ℕ) :
    work A n ≤ A * 2^n * (n+1)^2 := by
  induction n with
  | zero => simp [work]
  | succ n ih =>
    calc
      work A (n+1) = 2 * work A n + A * 2^n * (n+1) := rfl
      _ ≤ 2 * (A * 2^n * (n+1)^2) + A * 2^n * (n+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 ih) _
      _ = A * 2^n * (2 * (n+1)^2 + (n+1)) := by ring
      _ ≤ A * 2^n * (2 * (n+1+1)^2) := by
        apply Nat.mul_le_mul_left
        nlinarith
      _ = A * 2^(n+1) * (n+1+1)^2 := by rw [pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_271525.main := by
  intro n p hp A
  constructor
  · intro k
    rw [mo271525_tree_product]
    simpa only [Nat.zero_add] using mo271525_coefficient p (Finset.range (2^n)) k
  · exact mo271525_work_bound A n
