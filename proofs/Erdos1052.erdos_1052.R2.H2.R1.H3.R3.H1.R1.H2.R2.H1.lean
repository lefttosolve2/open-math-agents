import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R2.H1.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2.H1 := by
  intro c hc_odd _ _ hc225 hcore a S b u ha hScard _ hSprime hbal _
  have hc_pos : 0 < c := by omega
  have h2_not_mem : 2 ∉ c.primeFactors := by
    intro h2
    have hdvd : 2 ∣ c := Nat.dvd_of_mem_primeFactors h2
    obtain ⟨k, hk⟩ := hc_odd
    omega
  have hcop : Nat.Coprime (2 ^ a) c := by
    refine Nat.Coprime.pow_left a ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k, hk⟩ := hc_odd; omega)
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp only [b]
    rw [Nat.primeFactors_mul (by positivity) hc_pos.ne', Nat.primeFactors_pow 2 (by omega),
      Nat.Prime.primeFactors Nat.prime_two]
    ext p
    simp [Finset.mem_union]
  have hu_eq : u = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    dsimp only [u]
    rw [hb_pf, prod_insert h2_not_mem]
    have hfac2 : b.factorization 2 = a := by
      dsimp only [b]
      rw [Nat.factorization_mul (by positivity) hc_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by obtain ⟨k, hk⟩ := hc_odd; omega), add_zero]
    rw [hfac2]
    congr 1
    refine prod_congr rfl (fun q hq => ?_)
    have hq2 : q ≠ 2 := fun h => h2_not_mem (h ▸ hq)
    have hfacq : b.factorization q = c.factorization q := by
      dsimp only [b]
      rw [Nat.factorization_mul (by positivity) hc_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq2, zero_add]
    rw [hfacq]
  have hu_gt : 2 * b < u := by
    rw [hu_eq]
    dsimp only [b]
    have h1 : 2 ^ a * (2 * c) < (1 + 2 ^ a) * (2 * c) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h2 : (1 + 2 ^ a) * (2 * c) ≤ (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
      Nat.mul_le_mul_left _ hcore
    linarith
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    prod_pos (fun p hp => (hSprime p hp).1.pos)
  have hprod_le : ∏ p ∈ S, p ≤ ∏ p ∈ S, (1 + p) :=
    prod_le_prod' (fun p _ => Nat.le_add_left p 1)
  have hlt : (2 * b) * ∏ p ∈ S, p < u * ∏ p ∈ S, (1 + p) := by
    calc (2 * b) * ∏ p ∈ S, p < u * ∏ p ∈ S, p := Nat.mul_lt_mul_of_pos_right hu_gt hprod_pos
      _ ≤ u * ∏ p ∈ S, (1 + p) := Nat.mul_le_mul_left u hprod_le
  omega
