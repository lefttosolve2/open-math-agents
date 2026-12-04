import OMAStatements.S_arxiv_2304_11709
import Mathlib

open OMA.S_arxiv_2304_11709
open Polynomial

lemma cartier_coeff (p : ℕ) [hp : Fact p.Prime] (f : (ZMod p)[X]) (j : ℕ) :
    (cartier p f).coeff j = f.coeff ((j + 1) * p - 1) := by
  have h1 := hp.out.one_lt
  rw [cartier, coeff_divX, coeff_contract hp.out.ne_zero]
  have : (j + 1) * p = ((j + 1) * p - 1) + 1 := by
    have : 1 ≤ (j + 1) * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  rw [this, coeff_X_mul]
  congr 1

lemma desc_val (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    (((m + (p - 1)).descFactorial (p - 1) : ℕ) : ZMod p) = if p ∣ m then -1 else 0 := by
  have h1 := hp.out.one_lt
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ZMod.wilsons_lemma]
  have luc := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (m + (p - 1)) (p - 1) p hp
  have hc : ((Nat.choose (m + (p - 1)) (p - 1) : ℕ) : ZMod p) =
      ((Nat.choose ((m + (p - 1)) % p) ((p - 1) % p) * Nat.choose ((m + (p - 1)) / p) ((p - 1) / p) : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr luc
  rw [hc]
  have hp1 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have hp2 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  rw [hp1, hp2, Nat.choose_zero_right, mul_one]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < p ∧ m = r + p * q := ⟨m / p, m % p, Nat.mod_lt _ (by omega), (Nat.mod_add_div m p).symm⟩
  by_cases hr0 : r = 0
  · subst hr0
    have hd : p ∣ 0 + p * q := ⟨q, by ring⟩
    rw [if_pos hd]
    have : (0 + p * q + (p - 1)) % p = p - 1 := by
      rw [show 0 + p * q + (p - 1) = (p - 1) + p * q by ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.choose_self]; simp
  · have hd : ¬ p ∣ r + p * q := by
      intro h
      have : p ∣ r := (Nat.dvd_add_right (dvd_mul_right p q)).mp (by rwa [add_comm] at h)
      exact hr0 (Nat.eq_zero_of_dvd_of_lt this hr)
    rw [if_neg hd]
    have : (r + p * q + (p - 1)) % p = r - 1 := by
      rw [show r + p * q + (p - 1) = (r - 1) + p * (q + 1) by
        have : p * (q + 1) = p * q + p := by ring
        omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem X_main : ∀ (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]),
    cartier p f ^ p = -(derivative^[p - 1] f) := by
  intro p hp f
  have h1 := hp.out.one_lt
  rw [← ZMod.expand_card]
  ext m
  rw [coeff_expand (by omega), coeff_neg, coeff_iterate_derivative, nsmul_eq_mul, desc_val]
  by_cases hd : p ∣ m
  · rw [if_pos hd, if_pos hd, cartier_coeff]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (by omega)]
    have : (q + 1) * p - 1 = p * q + (p - 1) := by
      have : (q + 1) * p = p * q + p := by ring
      omega
    rw [this]; ring
  · rw [if_neg hd, if_neg hd]; simp


theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := X_main
