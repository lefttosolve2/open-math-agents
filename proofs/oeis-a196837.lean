import OMAStatements.S_oeis_a196837

-- Problem: OEIS A196837 (oeis-a196837)
-- Credit: @jbarrentine
-- Idea: reverse ∏(X - k) to get ∏(1 - kX); the sum of the products with one factor removed
-- is the derivative of ∏(X - k), which supplies the factor (n - m).

namespace OMA.S_oeis_a196837.Proof
open Polynomial

lemma rev_linear (k : ℤ) : reverse (X - C k) = 1 - (k • X : ℤ[X]) := by
  have h1 : reverse (1 : ℤ[X]) = 1 := by simpa using reverse_C (1 : ℤ)
  have hX : reverse (X : ℤ[X]) = 1 := by simpa [h1] using reverse_mul_X (1 : ℤ[X])
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C]
  simp [smul_eq_C_mul, hX]
  ring

lemma rev_prod (S : Finset ℕ) :
    reverse (∏ k ∈ S, (X - C (k:ℤ))) = ∏ k ∈ S, (1 - (k : ℤ) • (X:ℤ[X])) := by
  induction S using Finset.induction_on with
  | empty => simpa using reverse_C (1 : ℤ)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih, rev_linear]

lemma coeff_one_sub (S : Finset ℕ) (m : ℕ) (hm : m ≤ S.card) :
    (∏ k ∈ S, (1 - (k : ℤ) • (X:ℤ[X]))).coeff m =
      (∏ k ∈ S, (X - C (k:ℤ))).coeff (S.card - m) := by
  rw [← rev_prod, coeff_reverse, natDegree_finsetProd_X_sub_C_eq_card, revAt_le hm]

lemma T_eq (n m : ℕ) (hm : m < n) :
    T n m = ((n : ℤ) - m) * (∏ k ∈ Finset.Icc 1 n, (X - C (k:ℤ))).coeff (n - m) := by
  have hcard : ∀ j ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).erase j).card = n - 1 := by
    intro j hj
    rw [Finset.card_erase_of_mem hj, Nat.card_Icc]
    omega
  unfold T P
  rw [finsetSum_coeff]
  rw [Finset.sum_congr rfl (fun j hj => by
    rw [coeff_one_sub _ m (by rw [hcard j hj]; omega), hcard j hj])]
  rw [← finsetSum_coeff]
  have hd := derivative_prod_finset (s := Finset.Icc 1 n) (f := fun k : ℕ => (X - C (k:ℤ)))
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one] at hd
  rw [← hd, coeff_derivative]
  have : n - 1 - m + 1 = n - m := by omega
  rw [this]
  have : ((n - 1 - m : ℕ) : ℤ) = (n:ℤ) - 1 - m := by omega
  rw [this]
  ring

lemma s1_eq (n m : ℕ) (hm : m ≤ n) :
    s1 (n + 1) (n + 1 - m) = (∏ k ∈ Finset.Icc 1 n, (X - C (k:ℤ))).coeff (n - m) := by
  unfold s1
  rw [Finset.prod_range_succ', show n + 1 - m = (n - m) + 1 by omega]
  simp only [Nat.cast_zero, C_0, sub_zero, coeff_mul_X]
  congr 1
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  push_cast
  ring_nf

end OMA.S_oeis_a196837.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a196837.main := by
  intro n hn m hm
  rw [OMA.S_oeis_a196837.Proof.T_eq n m hm, OMA.S_oeis_a196837.Proof.s1_eq n m hm.le]

