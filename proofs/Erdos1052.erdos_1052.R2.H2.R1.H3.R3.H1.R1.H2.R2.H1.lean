import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos1052_Up76991_H1

open Finset
open scoped BigOperators

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2.H1 := by
  intro c hc_odd _ _ hc225 hcore a S b u ha5 _ _ hSprime heq _
  have hc_pos : 0 < c := by omega
  have h2a_ne : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero a (by norm_num)
  have h2_not_c : 2 ∉ c.primeFactors := by
    intro h2
    have h2c : 2 ∣ c := Nat.dvd_of_mem_primeFactors h2
    obtain ⟨m, hm⟩ := hc_odd
    omega
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a_ne hc_pos.ne', Nat.primeFactors_pow 2 (by omega : a ≠ 0),
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hb_f2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a_ne hc_pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by
        intro h2c; obtain ⟨m, hm⟩ := hc_odd; omega), add_zero]
  have hb_fq : ∀ q ∈ c.primeFactors, b.factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2_not_c (h ▸ hq)
    dsimp only [b]
    rw [Nat.factorization_mul h2a_ne hc_pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq2, zero_add]
  have hu_eq : u = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    dsimp only [u]
    rw [hb_pf, Finset.prod_insert h2_not_c, hb_f2]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [hb_fq q hq]
  have h2b_lt_u : 2 * b < u := by
    rw [hu_eq]
    have h1 : 2 ^ a * (2 * c) < (1 + 2 ^ a) * (2 * c) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h2 : (1 + 2 ^ a) * (2 * c) ≤ (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
      Nat.mul_le_mul_left _ hcore
    have h3 : 2 * b = 2 ^ a * (2 * c) := by dsimp only [b]; ring
    omega
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hSprime p hp).1.pos
  have hprod_le : ∏ p ∈ S, p ≤ ∏ p ∈ S, (1 + p) :=
    Finset.prod_le_prod' fun p _ => by omega
  have hstrict : (2 * b) * ∏ p ∈ S, p < u * ∏ p ∈ S, (1 + p) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2b_lt_u hprod_pos) (Nat.mul_le_mul_left u hprod_le)
  omega

end OMA.Proof_Erdos1052_Up76991_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2.H1 :=
  OMA.Proof_Erdos1052_Up76991_H1.solution_aux
