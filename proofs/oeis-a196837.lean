import OMAStatements.S_oeis_a196837
import Mathlib

open OMA.S_oeis_a196837 Polynomial

/-- `B_S(y) = ∏_{k ∈ S} (y - k)`. -/
noncomputable def OMA.a196837_B (S : Finset ℕ) : ℤ[X] := ∏ k ∈ S, (X - C (k : ℤ))

theorem OMA.a196837_deg (S : Finset ℕ) : (OMA.a196837_B S).natDegree ≤ S.card := by
  unfold OMA.a196837_B
  rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, le_refl]

/-- `∏_{k ∈ S} (1 - k x)` is the reflection of `∏_{k ∈ S} (x - k)`. -/
theorem OMA.a196837_refl (S : Finset ℕ) :
    ∏ k ∈ S, (1 - (k : ℤ) • (X : ℤ[X])) = reflect S.card (OMA.a196837_B S) := by
  induction S using Finset.induction_on with
  | empty => simp [OMA.a196837_B]
  | insert a s ha ih =>
    have hB : OMA.a196837_B (insert a s) = (X - C (a : ℤ)) * OMA.a196837_B s := by
      unfold OMA.a196837_B
      rw [Finset.prod_insert ha]
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, hB, add_comm s.card 1,
      reflect_mul _ _ (natDegree_X_sub_C_le _) (OMA.a196837_deg s)]
    congr 1
    rw [reflect_sub, reflect_one_X, reflect_C, pow_one]
    simp only [zsmul_eq_mul, map_natCast, Int.cast_natCast, mul_comm]

theorem OMA.a196837_TB (n m : ℕ) (hm : m < n) :
    T n m = (n - m : ℤ) * (OMA.a196837_B (Finset.Icc 1 n)).coeff (n - m) := by
  unfold T P
  rw [finset_sum_coeff]
  have h1 : ∀ j ∈ Finset.Icc 1 n,
      (∏ k ∈ (Finset.Icc 1 n).erase j, (1 - (k : ℤ) • (X : ℤ[X]))).coeff m =
        (OMA.a196837_B ((Finset.Icc 1 n).erase j)).coeff (n - 1 - m) := by
    intro j hj
    rw [OMA.a196837_refl, coeff_reflect, Finset.card_erase_of_mem hj, Nat.card_Icc,
      revAt_le (by omega)]
    congr 1
  rw [Finset.sum_congr rfl h1, ← finset_sum_coeff]
  have h2 : ∑ j ∈ Finset.Icc 1 n, OMA.a196837_B ((Finset.Icc 1 n).erase j) =
      derivative (OMA.a196837_B (Finset.Icc 1 n)) := by
    unfold OMA.a196837_B
    rw [derivative_prod_finset]
    simp
  rw [h2, coeff_derivative, show n - 1 - m + 1 = n - m by omega, mul_comm]
  congr 1
  rw [show (n : ℤ) - m = ((n - m : ℕ) : ℤ) by omega, show n - m = n - 1 - m + 1 by omega]
  push_cast
  ring

theorem OMA.a196837_range (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (X - C (j : ℤ)) = X * OMA.a196837_B (Finset.Icc 1 n) := by
  induction n with
  | zero => simp [OMA.a196837_B]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, OMA.a196837_B, OMA.a196837_B,
      Finset.prod_Icc_succ_top (by omega)]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a196837.main := by
  intro n _ m hm
  rw [OMA.a196837_TB n m hm]
  unfold s1
  rw [OMA.a196837_range, show n + 1 - m = (n - m) + 1 by omega, coeff_X_mul]
