import OMAStatements.S_mo_12310
import Mathlib

/-!
For each `S`: `∑_{|T|=k} (-1)^{∑_{j∈T} deg j}` is the `X^k`-coefficient of
`∏_j (1 + (-1)^{deg j} X) = (1-X)^o (1+X)^{|R|-o}` (`Finset.prod_add`), and it equals
`C(|R|,k) - 2·#odd`. Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_12310

open Finset Polynomial

variable {R : Type} [Fintype R] [DecidableEq R]

lemma coeff_prod (e : R → ℤ) (k : ℕ) :
    coeff (∏ j : R, (C (e j) * X + 1)) k =
      ∑ T ∈ (univ : Finset R).powersetCard k, ∏ j ∈ T, e j := by
  rw [Finset.prod_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro t _
  rw [prod_const_one, mul_one, prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow]
  by_cases h : t.card = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

lemma prod_eq (d : R → ℕ) :
    ∏ j : R, (C ((-1 : ℤ) ^ d j) * X + 1) =
      (1 - X) ^ (univ.filter (fun j => d j % 2 = 1)).card *
        (1 + X) ^ (Fintype.card R - (univ.filter (fun j => d j % 2 = 1)).card) := by
  rw [← prod_filter_mul_prod_filter_not univ (fun j => d j % 2 = 1)]
  have h1 : ∀ j ∈ univ.filter (fun j => d j % 2 = 1),
      C ((-1 : ℤ) ^ d j) * X + 1 = 1 - X := by
    intro j hj
    simp only [mem_filter] at hj
    have : (-1 : ℤ) ^ d j = -1 := Odd.neg_one_pow (Nat.odd_iff.2 hj.2)
    rw [this, map_neg, map_one]; ring
  have h2 : ∀ j ∈ univ.filter (fun j => ¬ d j % 2 = 1),
      C ((-1 : ℤ) ^ d j) * X + 1 = 1 + X := by
    intro j hj
    simp only [mem_filter] at hj
    have : (-1 : ℤ) ^ d j = 1 := Even.neg_one_pow (Nat.even_iff.2 (by omega))
    rw [this, map_one]; ring
  rw [prod_congr rfl h1, prod_congr rfl h2, prod_const, prod_const]
  congr 2
  have := card_filter_add_card_filter_not (s := (univ : Finset R)) (fun j => d j % 2 = 1)
  rw [card_univ] at this
  omega

lemma sum_sign (d : R → ℕ) (k : ℕ) :
    ∑ T ∈ (univ : Finset R).powersetCard k, ∏ j ∈ T, (-1 : ℤ) ^ d j =
      (Nat.choose (Fintype.card R) k : ℤ) -
        2 * ((((univ : Finset R).powersetCard k).filter
          (fun T => (∑ j ∈ T, d j) % 2 = 1)).card : ℤ) := by
  have h : ∀ T ∈ (univ : Finset R).powersetCard k, ∏ j ∈ T, (-1 : ℤ) ^ d j =
      1 - 2 * (if (∑ j ∈ T, d j) % 2 = 1 then (1 : ℤ) else 0) := by
    intro T _
    rw [prod_pow_eq_pow_sum]
    rcases Nat.even_or_odd (∑ j ∈ T, d j) with he | ho
    · have he' := Nat.even_iff.1 he
      rw [he.neg_one_pow, if_neg (by omega)]; ring
    · rw [ho.neg_one_pow, if_pos (Nat.odd_iff.1 ho)]; ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, ← mul_sum, sum_boole, card_powersetCard,
    card_univ]
  simp

lemma key (d : R → ℕ) (k : ℕ) :
    (2 : ℤ) * ((((univ : Finset R).powersetCard k).filter
        (fun T => (∑ j ∈ T, d j) % 2 = 1)).card : ℤ) =
      (Nat.choose (Fintype.card R) k : ℤ) -
        coeff ((1 - X) ^ (univ.filter (fun j => d j % 2 = 1)).card *
          (1 + X) ^ (Fintype.card R - (univ.filter (fun j => d j % 2 = 1)).card) : ℤ[X]) k := by
  rw [← prod_eq, coeff_prod, sum_sign]
  ring

end OMA.P_mo_12310

open OMA.P_mo_12310 OMA.S_mo_12310 Finset Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  dsimp only
  unfold oddCount oddColumns
  exact key (degreeInto adj S) (m - S.card)
