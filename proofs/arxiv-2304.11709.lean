import OMAStatements.S_arxiv_2304_11709
import Mathlib

open Polynomial

theorem OMA.desc_zero (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : ¬ p ∣ n) :
    ((n + (p - 1)).descFactorial (p - 1) : ZMod p) = 0 := by
  have hp1 := hp.out.one_lt
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hr : n % p ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have hrlt : n % p < p := Nat.mod_lt _ (by omega)
  apply Finset.prod_eq_zero (i := n % p - 1)
  · simp only [Finset.mem_range]; omega
  · have h := Nat.div_add_mod n p
    have : n + (p - 1) - (n % p - 1) = p * (n / p + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [this]; simp

theorem OMA.desc_neg (p : ℕ) [hp : Fact p.Prime] (q : ℕ) :
    ((p * q + (p - 1)).descFactorial (p - 1) : ZMod p) = -1 := by
  have hp1 := hp.out.one_lt
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have : ∏ i ∈ Finset.range (p - 1), ((p * q + (p - 1) - i : ℕ) : ZMod p)
      = ∏ i ∈ Finset.range (p - 1), ((p - 1 - i : ℕ) : ZMod p) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    have : p * q + (p - 1) - i = p * q + (p - 1 - i) := by omega
    rw [this]; simp
  rw [this, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  exact ZMod.wilsons_lemma p

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p hp f
  have hp1 := hp.out.one_lt
  show (contract p (X * f)).divX ^ p = -(derivative^[p - 1] f)
  rw [← ZMod.expand_card]
  ext n
  rw [coeff_expand (by omega), coeff_neg, coeff_iterate_derivative, nsmul_eq_mul]
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    rw [OMA.desc_neg, coeff_divX, coeff_contract (by omega), Nat.mul_div_cancel_left _ (by omega)]
    have : (q + 1) * p = (p * q + (p - 1)) + 1 := by rw [Nat.add_mul, one_mul, mul_comm]; omega
    rw [this, coeff_X_mul]; ring
  · rw [OMA.desc_zero p n h]; simp
