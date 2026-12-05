import OMAStatements.S_mo_427719
import Mathlib

open OMA.S_mo_427719 Finset Polynomial

namespace helper427719

variable (a : ℕ → ℂ)

lemma B_eq (j : ℕ) :
    binomialPolynomial j = C ((j.factorial : ℂ)⁻¹) * descPochhammer ℂ j := by
  rw [binomialPolynomial, descPochhammer_map]

lemma B_eval (j : ℕ) (y : ℂ) :
    (binomialPolynomial j).eval y = (j.factorial : ℂ)⁻¹ * (descPochhammer ℂ j).eval y := by
  rw [B_eq, eval_mul, eval_C]

lemma B0_eval (y : ℂ) : (binomialPolynomial 0).eval y = 1 := by
  rw [B_eval]; simp

lemma dp_fd (m : ℕ) (x : ℂ) :
    (descPochhammer ℂ (m + 1)).eval (x + 1)
      = (descPochhammer ℂ (m + 1)).eval x + (m + 1) * (descPochhammer ℂ m).eval x := by
  have h1 : (descPochhammer ℂ (m + 1)).eval (x + 1)
      = (x + 1) * (descPochhammer ℂ m).eval x := by
    rw [descPochhammer_succ_left]
    simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one, add_sub_cancel_right]
  have h2 := descPochhammer_succ_eval (S := ℂ) m x
  rw [h1, h2]; ring

lemma B_fd (m : ℕ) (x : ℂ) :
    (binomialPolynomial (m + 1)).eval (x + 1)
      = (binomialPolynomial (m + 1)).eval x + (binomialPolynomial m).eval x := by
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hfac : ((m.factorial : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hcoef : (((m + 1).factorial : ℂ))⁻¹ * ((m : ℂ) + 1) = ((m.factorial : ℂ))⁻¹ := by
    have h1 : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, mul_inv]
    field_simp
  rw [B_eval, B_eval, B_eval, dp_fd, mul_add]
  congr 1
  rw [← mul_assoc, hcoef]

lemma entry_tri (i : ℕ) : ∀ k, k ≤ i → entry a i k = 0 := by
  induction i with
  | zero =>
    intro k hk
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    simp [entry]
  | succ i ih =>
    intro k hk
    rw [entry]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    rw [ih m (by omega), mul_zero]

lemma star (n : ℕ) (x : ℂ) :
    ∑ k ∈ range n, bell a n k *
        (∑ j ∈ range k, C (entry a j k) * binomialPolynomial j).eval x
      = ∑ j ∈ range n, entry a (j + 1) n * (binomialPolynomial j).eval x := by
  simp only [eval_finsetSum, eval_mul, eval_C]
  have hR : ∑ j ∈ range n, entry a (j + 1) n * (binomialPolynomial j).eval x
      = ∑ j ∈ range n, ∑ k ∈ range n,
          bell a n k * entry a j k * (binomialPolynomial j).eval x := by
    apply Finset.sum_congr rfl
    intro j _
    rw [entry, Finset.sum_mul]
  have hL : ∀ k ∈ range n,
      bell a n k * ∑ j ∈ range k, entry a j k * (binomialPolynomial j).eval x
        = ∑ j ∈ range n, bell a n k * entry a j k * (binomialPolynomial j).eval x := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hsub : ∑ j ∈ range k, bell a n k * (entry a j k * (binomialPolynomial j).eval x)
        = ∑ j ∈ range n, bell a n k * (entry a j k * (binomialPolynomial j).eval x) := by
      apply Finset.sum_subset
      · intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      · intro j _ hj
        rw [Finset.mem_range] at hj
        rw [entry_tri a j k (not_lt.mp hj), zero_mul, mul_zero]
    rw [Finset.mul_sum, hsub]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hR, Finset.sum_congr rfl hL, Finset.sum_comm]

lemma feq (n : ℕ) (x : ℂ) :
    (∑ j ∈ range n, C (entry a j n) * binomialPolynomial j).eval (x + 1)
      = (∑ j ∈ range n, C (entry a j n) * binomialPolynomial j).eval x
        + ∑ k ∈ range n, bell a n k *
            (∑ j ∈ range k, C (entry a j k) * binomialPolynomial j).eval x := by
  rw [star a n x]
  simp only [eval_finsetSum, eval_mul, eval_C]
  have key : ∑ j ∈ range n, entry a j n * (binomialPolynomial j).eval (x + 1)
      = ∑ j ∈ range n, entry a j n * (binomialPolynomial j).eval x
        + ∑ j ∈ range n, entry a j n *
            (if j = 0 then (0 : ℂ) else (binomialPolynomial (j - 1)).eval x) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | zero => simp [B0_eval]
    | succ m =>
      rw [B_fd m x]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      ring
  rw [key]
  congr 1
  cases n with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, if_pos, mul_zero, add_zero]
    rw [entry_tri a (N + 1) (N + 1) le_rfl, zero_mul, add_zero]

end helper427719

theorem OMA.solution : type_of% @OMA.S_mo_427719.main := by
  intro a ha
  refine ⟨fun n => ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j,
    fun n => rfl, ?_, ?_, ?_, ?_⟩
  · show (∑ j ∈ range 1, C (entry a j 1) * binomialPolynomial j) = 1
    rw [Finset.sum_range_one]
    simp [entry, helper427719.B_eq]
  · intro n hn
    show (∑ j ∈ range n, C (entry a j n) * binomialPolynomial j).eval 0 = 0
    rw [eval_finsetSum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [eval_mul, eval_C]
    cases j with
    | zero =>
      rw [show entry a 0 n = 0 by simp [entry, show n ≠ 1 from by omega], zero_mul]
    | succ m =>
      rw [helper427719.B_eval, descPochhammer_ne_zero_eval_zero (R := ℂ) (Nat.succ_ne_zero m),
        mul_zero, mul_zero]
  · intro n
    show (∑ j ∈ range n, C (entry a j n) * binomialPolynomial j).natDegree ≤ n - 1
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    rw [Finset.mem_range] at hj
    calc (C (entry a j n) * binomialPolynomial j).natDegree
        ≤ (binomialPolynomial j).natDegree := natDegree_C_mul_le _ _
      _ ≤ j := by
          rw [helper427719.B_eq]
          exact (natDegree_C_mul_le _ _).trans (le_of_eq (descPochhammer_natDegree ℂ j))
      _ ≤ n - 1 := by omega
  · intro n _ x
    exact helper427719.feq a n x
