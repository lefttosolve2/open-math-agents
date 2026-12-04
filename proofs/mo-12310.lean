import OMAStatements.S_mo_12310

open OMA.S_mo_12310

namespace OMA.P_mo_12310

open Finset Polynomial

theorem key {R : Type} [Fintype R] [DecidableEq R] (d : R → ℕ) (k : ℕ) :
    2 * ((((univ : Finset R).powersetCard k).filter fun T => (∑ j ∈ T, d j) % 2 = 1).card : ℤ) =
      (Nat.choose (Fintype.card R) k : ℤ) -
        coeff (((1 - X) ^ (univ.filter fun j => d j % 2 = 1).card *
          (1 + X) ^ (Fintype.card R - (univ.filter fun j => d j % 2 = 1).card)) : ℤ[X]) k := by
  have hprod : ((1 - X) ^ (univ.filter fun j => d j % 2 = 1).card *
      (1 + X) ^ (Fintype.card R - (univ.filter fun j => d j % 2 = 1).card) : ℤ[X])
      = ∏ j : R, (1 + C ((-1:ℤ) ^ d j) * X) := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => d j % 2 = 1)]
    congr 1
    · rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro j hj
      have hodd : Odd (d j) := Nat.odd_iff.2 (mem_filter.1 hj).2
      rw [hodd.neg_one_pow]; simp [sub_eq_add_neg]
    · have hc : Fintype.card R - (univ.filter fun j => d j % 2 = 1).card
          = (univ.filter fun j => ¬ d j % 2 = 1).card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset R))
          (fun j => d j % 2 = 1)
        rw [Finset.card_univ] at h1; omega
      rw [hc, ← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro j hj
      have heven : Even (d j) := Nat.even_iff.2 (by have := (mem_filter.1 hj).2; omega)
      rw [heven.neg_one_pow]; simp
  rw [hprod, Finset.prod_one_add]
  have hterm : ∀ T : Finset R, ∏ j ∈ T, (C ((-1:ℤ) ^ d j) * X : ℤ[X])
      = C ((-1:ℤ) ^ (∑ j ∈ T, d j)) * X ^ T.card := by
    intro T
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hf : (univ : Finset R).powerset.filter (fun T => k = T.card)
      = (univ : Finset R).powersetCard k := by
    ext T; simp [Finset.mem_powersetCard, eq_comm]
  rw [hf]
  have hs : ∀ T ∈ (univ : Finset R).powersetCard k, ((-1:ℤ) ^ (∑ j ∈ T, d j))
      = 1 - 2 * (if (∑ j ∈ T, d j) % 2 = 1 then 1 else 0) := by
    intro T _
    split_ifs with hodd
    · rw [(Nat.odd_iff.2 hodd).neg_one_pow]; norm_num
    · rw [(Nat.even_iff.2 (by omega)).neg_one_pow]; norm_num
  rw [Finset.sum_congr rfl hs, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [Finset.card_powersetCard]

end OMA.P_mo_12310

open Finset Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  exact OMA.P_mo_12310.key (degreeInto adj S) (m - S.card)
