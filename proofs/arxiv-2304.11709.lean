import OMAStatements.S_arxiv_2304_11709
import Mathlib

open Polynomial Finset OMA.S_arxiv_2304_11709

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p hp f
  have hp' : p.Prime := hp.out
  rw [← Polynomial.map_frobenius_expand, ZMod.frobenius_zmod, Polynomial.map_id]
  apply Polynomial.ext
  intro m
  rw [coeff_expand hp'.pos, coeff_neg, coeff_iterate_derivative, nsmul_eq_mul]
  by_cases hd : p ∣ m
  · rw [if_pos hd]
    obtain ⟨j, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp'.pos, cartier, coeff_divX, coeff_contract hp'.ne_zero]
    have hp0 := hp'.pos
    have hm : (j + 1) * p = p * j + (p - 1) + 1 := by
      rw [add_mul, mul_comm j p, one_mul]
      omega
    rw [hm, coeff_X_mul]
    have he : ((Nat.descFactorial (p * j + (p - 1)) (p - 1) : ℕ) : ZMod p) = -1 := by
      rw [← ZMod.wilsons_lemma p, ← Nat.descFactorial_self (p - 1)]
      simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply prod_congr rfl
      intro i hi
      have hi' : i ≤ p - 1 := (mem_range.mp hi).le
      rw [Nat.add_sub_assoc hi', Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_add]
    rw [he, neg_one_mul, neg_neg]
  · rw [if_neg hd]
    have hp0 : 0 < m % p := Nat.pos_of_ne_zero (fun hz => hd (Nat.dvd_of_mod_eq_zero hz))
    have hp1 : m % p < p := Nat.mod_lt _ hp'.pos
    have hprod : ((Nat.descFactorial (m + (p - 1)) (p - 1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply prod_eq_zero (i := m % p - 1) (mem_range.mpr (by omega))
      have heq : m + (p - 1) - (m % p - 1) = p * (m / p + 1) := by
        have he := Nat.mod_add_div m p
        rw [Nat.mul_add, mul_one]
        omega
      rw [heq, Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
    rw [hprod, zero_mul, neg_zero]
