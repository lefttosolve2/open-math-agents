import OMAStatements.S_mo_12310
import Mathlib

open Finset Polynomial

theorem OMA.X12310.negpow (N : ℕ) : ((-1 : ℤ) ^ N) = 1 - 2 * (if N % 2 = 1 then 1 else 0) := by
  rcases Nat.even_or_odd N with h | h
  · rw [h.neg_one_pow, if_neg (by rw [Nat.even_iff] at h; omega)]; ring
  · rw [h.neg_one_pow, if_pos (Nat.odd_iff.1 h)]; ring

theorem OMA.X12310.prodeq (R : Type) [Fintype R] [DecidableEq R] (d : R → ℕ) :
    ((1 - X) ^ (univ.filter (fun j => d j % 2 = 1)).card *
      (1 + X) ^ (Fintype.card R - (univ.filter (fun j => d j % 2 = 1)).card) : ℤ[X]) =
      ∏ j, (C ((-1 : ℤ) ^ (d j)) * X + 1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => d j % 2 = 1)]
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset R))
    (fun j => d j % 2 = 1)
  rw [Finset.card_univ] at hc
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => 1 - X), Finset.prod_const]
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [(Nat.odd_iff.2 hj.2).neg_one_pow]
    simp; ring
  · rw [Finset.prod_congr rfl (g := fun _ => 1 + X), Finset.prod_const]
    · congr 1; omega
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [(Nat.even_iff.2 (by omega)).neg_one_pow]
    simp; ring

theorem OMA.X12310.coeffeq (R : Type) [Fintype R] [DecidableEq R] (d : R → ℕ) (k : ℕ) :
    coeff (∏ j, (C ((-1 : ℤ) ^ (d j)) * X + 1) : ℤ[X]) k =
      ∑ T ∈ (univ : Finset R).powersetCard k, ∏ j ∈ T, (-1 : ℤ) ^ (d j) := by
  rw [Finset.prod_add, finset_sum_coeff]
  have : ∀ t ∈ (univ : Finset R).powerset,
      coeff ((∏ j ∈ t, C ((-1 : ℤ) ^ (d j)) * X) * ∏ j ∈ univ \ t, (1 : ℤ[X])) k =
      if t.card = k then ∏ j ∈ t, (-1 : ℤ) ^ (d j) else 0 := by
    intro t _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
      coeff_C_mul_X_pow]
    by_cases h : t.card = k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.powersetCard_eq_filter]

theorem OMA.X12310.key (R : Type) [Fintype R] [DecidableEq R] (d : R → ℕ) (k : ℕ) :
    2 * ((((univ : Finset R).powersetCard k).filter
      (fun T => (∑ j ∈ T, d j) % 2 = 1)).card : ℤ) =
    (Nat.choose (Fintype.card R) k : ℤ) -
      coeff (((1 - X) ^ (univ.filter (fun j => d j % 2 = 1)).card *
        (1 + X) ^ (Fintype.card R - (univ.filter (fun j => d j % 2 = 1)).card)) : ℤ[X]) k := by
  rw [OMA.X12310.prodeq, OMA.X12310.coeffeq]
  have h1 : ∀ T ∈ (univ : Finset R).powersetCard k, ∏ j ∈ T, (-1 : ℤ) ^ (d j) =
      1 - 2 * (if (∑ j ∈ T, d j) % 2 = 1 then 1 else 0) := by
    intro T _
    rw [Finset.prod_pow_eq_pow_sum, OMA.X12310.negpow]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  exact OMA.X12310.key R (fun j => OMA.S_mo_12310.degreeInto adj S j) (m - S.card)
