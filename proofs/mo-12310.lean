import OMAStatements.S_mo_12310
import Mathlib

open Finset Polynomial in
theorem OMA.sign_sum_207 {α : Type} (P : Finset α) (s : α → ℕ) :
    (∑ T ∈ P, ((-1 : ℤ) ^ s T)) = (P.card : ℤ) - 2 * ((P.filter fun T => s T % 2 = 1).card : ℤ) := by
  have h : ∀ T, ((-1 : ℤ) ^ s T) = 1 - 2 * (if s T % 2 = 1 then 1 else 0) := by
    intro T
    rcases Nat.even_or_odd (s T) with h | h
    · rw [h.neg_one_pow, if_neg (by rw [Nat.even_iff] at h; omega)]; ring
    · rw [h.neg_one_pow, if_pos (Nat.odd_iff.mp h)]; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_boole]

open Finset Polynomial in
theorem OMA.prod_coeff_207 {R : Type} [Fintype R] [DecidableEq R] (ε : R → ℤ) (k : ℕ) :
    coeff (∏ j : R, (1 + C (ε j) * X)) k = ∑ T ∈ (univ : Finset R).powersetCard k, ∏ j ∈ T, ε j := by
  have h1 : (∏ j : R, (1 + C (ε j) * X)) = ∏ j : R, (C (ε j) * X + 1) := by
    simp only [add_comm]
  rw [h1, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  split_ifs with h1 h2 h2 <;> first | rfl | omega

open Finset Polynomial in
theorem OMA.key_207 {R : Type} [Fintype R] [DecidableEq R] (f : R → ℕ) (k : ℕ) :
    2 * ((((univ : Finset R).powersetCard k).filter fun T => (∑ j ∈ T, f j) % 2 = 1).card : ℤ) =
      (Nat.choose (Fintype.card R) k : ℤ) -
        coeff ((1 - X) ^ ((univ.filter fun j => f j % 2 = 1).card) *
          (1 + X) ^ (Fintype.card R - (univ.filter fun j => f j % 2 = 1).card) : ℤ[X]) k := by
  have hprod : ((1 - X) ^ ((univ.filter fun j => f j % 2 = 1).card) *
          (1 + X) ^ (Fintype.card R - (univ.filter fun j => f j % 2 = 1).card) : ℤ[X]) =
        ∏ j : R, (1 + C ((-1 : ℤ) ^ f j) * X) := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => f j % 2 = 1)]
    have hc : (univ.filter fun j => ¬ f j % 2 = 1).card =
        Fintype.card R - (univ.filter fun j => f j % 2 = 1).card := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset R))
        (fun j => f j % 2 = 1)
      rw [Finset.card_univ] at this
      omega
    rw [← hc]
    congr 1
    · rw [Finset.prod_congr rfl (g := fun _ => (1 - X : ℤ[X])), Finset.prod_const]
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [(Nat.odd_iff.mpr hj.2).neg_one_pow]; simp [sub_eq_add_neg]
    · rw [Finset.prod_congr rfl (g := fun _ => (1 + X : ℤ[X])), Finset.prod_const]
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [(Nat.even_iff.mpr (by omega)).neg_one_pow]; simp
  rw [hprod, OMA.prod_coeff_207]
  simp only [Finset.prod_pow_eq_pow_sum]
  rw [OMA.sign_sum_207 _ (fun T => ∑ j ∈ T, f j), Finset.card_powersetCard, Finset.card_univ]
  ring

open Finset Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  exact OMA.key_207 (OMA.S_mo_12310.degreeInto adj S) (m - S.card)
