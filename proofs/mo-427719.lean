import OMAStatements.S_mo_427719
import Mathlib

/-!
# Proof of MO 427719: Bell array powers and binomial polynomial recurrence

Define `P n = ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j`.
* `P 1 = 1` directly from `entry a 0 1 = 1` and `binomialPolynomial 0 = 1`.
* For `n > 1`, `entry a 0 n = 0` and `(descPochhammer ℂ (j + 1)).eval 0 = 0`, so `(P n).eval 0 = 0`.
* Each summand for `j < n` has `natDegree ≤ j ≤ n - 1`, so `(P n).natDegree ≤ n - 1`.
* By induction on `j`, `entry a j k = 0` whenever `k ≤ j`. Applying Pascal's identity
  `(binomialPolynomial (j + 1)).eval (x + 1) = (binomialPolynomial (j + 1)).eval x + (binomialPolynomial j).eval x`,
  unfolding `entry a (j + 1) (m + 1)`, swapping summation order, and trimming each inner sum from
  `range m` to `range k` gives `(P n).eval (x + 1) = (P n).eval x + ∑ k ∈ range n, bell a n k * (P k).eval x`.
-/

-- Credit: @Oceanswave

open Finset Polynomial OMA.S_mo_427719

private lemma entry_eq_zero_of_le (a : ℕ → ℂ) : ∀ j k : ℕ, k ≤ j → entry a j k = 0
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [entry, hk0]
  | j + 1, k, hk => by
    dsimp only [entry]
    apply Finset.sum_eq_zero
    intro m hm
    rw [entry_eq_zero_of_le a j m (by have := Finset.mem_range.mp hm; omega), mul_zero]

private lemma binomialPolynomial_eval_zero_idx (x : ℂ) :
    (binomialPolynomial 0).eval x = 1 := by
  simp [binomialPolynomial, descPochhammer_zero]

private lemma binomialPolynomial_eval_add_one (j : ℕ) (x : ℂ) :
    (binomialPolynomial (j + 1)).eval (x + 1) =
      (binomialPolynomial (j + 1)).eval x + (binomialPolynomial j).eval x := by
  simp only [binomialPolynomial, descPochhammer_map, eval_mul, eval_C]
  have h1 : (descPochhammer ℂ (j + 1)).eval (x + 1) = (x + 1) * (descPochhammer ℂ j).eval x := by
    rw [descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_X, eval_one,
      add_sub_cancel_right]
  have h2 : (descPochhammer ℂ (j + 1)).eval x = (descPochhammer ℂ j).eval x * (x - j) :=
    descPochhammer_succ_eval j x
  rw [h1, h2]
  have hfac : ((j + 1).factorial : ℂ) = ((j : ℂ) + 1) * (j.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hj1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hprod : ((j : ℂ) + 1) * (j.factorial : ℂ) ≠ 0 := mul_ne_zero hj1 hjf
  rw [hfac]
  field_simp [hprod, hjf]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_427719.main := by
  intro a _
  let P : ℕ → Polynomial ℂ := fun n => ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j
  refine ⟨P, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · simp [P, Finset.range_one, entry, binomialPolynomial, descPochhammer_zero]
  · intro n hn
    dsimp only [P]
    rw [eval_finsetSum]
    apply Finset.sum_eq_zero
    intro j _
    rw [eval_mul, eval_C, binomialPolynomial, descPochhammer_map, eval_mul, eval_C,
      descPochhammer_eval_zero]
    cases j with
    | zero => simp [entry, Nat.ne_of_gt hn]
    | succ _ => simp
  · intro n
    dsimp only [P]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hlt : j < n := Finset.mem_range.mp hj
    calc (C (entry a j n) * binomialPolynomial j).natDegree
        ≤ (C (entry a j n)).natDegree + (binomialPolynomial j).natDegree := natDegree_mul_le
      _ = (binomialPolynomial j).natDegree := by rw [natDegree_C, zero_add]
      _ ≤ (C ((j.factorial : ℂ)⁻¹)).natDegree + (descPochhammer ℂ j).natDegree := by
          rw [binomialPolynomial, descPochhammer_map]
          exact natDegree_mul_le
      _ = j := by rw [natDegree_C, zero_add, descPochhammer_natDegree]
      _ ≤ n - 1 := by omega
  · intro n hn x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hPeval : ∀ (r : ℕ) (y : ℂ),
        (P r).eval y = ∑ j ∈ range r, entry a j r * (binomialPolynomial j).eval y := by
      intro r y
      dsimp only [P]
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C]
    rw [hPeval (m + 1) (x + 1), hPeval (m + 1) x, Finset.sum_range_succ', Finset.sum_range_succ']
    have hsplit :
        (∑ j ∈ range m, entry a (j + 1) (m + 1) * (binomialPolynomial (j + 1)).eval (x + 1)) =
          (∑ j ∈ range m, entry a (j + 1) (m + 1) * (binomialPolynomial (j + 1)).eval x) +
          ∑ j ∈ range m, entry a (j + 1) (m + 1) * (binomialPolynomial j).eval x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [binomialPolynomial_eval_add_one, mul_add]
    rw [hsplit, binomialPolynomial_eval_zero_idx (x + 1), binomialPolynomial_eval_zero_idx x]
    have hrec :
        (∑ j ∈ range m, entry a (j + 1) (m + 1) * (binomialPolynomial j).eval x) =
          ∑ k ∈ range (m + 1), bell a (m + 1) k * (P k).eval x := by
      calc (∑ j ∈ range m, entry a (j + 1) (m + 1) * (binomialPolynomial j).eval x)
          = ∑ j ∈ range m, (∑ k ∈ range (m + 1), bell a (m + 1) k * entry a j k) *
              (binomialPolynomial j).eval x := by
              refine Finset.sum_congr rfl fun j _ => rfl
        _ = ∑ j ∈ range m, ∑ k ∈ range (m + 1),
              bell a (m + 1) k * (entry a j k * (binomialPolynomial j).eval x) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
        _ = ∑ k ∈ range (m + 1), ∑ j ∈ range m,
              bell a (m + 1) k * (entry a j k * (binomialPolynomial j).eval x) := Finset.sum_comm
        _ = ∑ k ∈ range (m + 1), bell a (m + 1) k *
              (∑ j ∈ range m, entry a j k * (binomialPolynomial j).eval x) := by
              refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ k ∈ range (m + 1), bell a (m + 1) k * (P k).eval x := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [hPeval k x]
              congr 1
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              refine (Finset.sum_subset (Finset.range_mono hkm) ?_).symm
              intro j _ hjnot
              have hkj : k ≤ j := by
                rw [Finset.mem_range] at hjnot
                omega
              rw [entry_eq_zero_of_le a j k hkj, zero_mul]
    rw [hrec]
    ring
