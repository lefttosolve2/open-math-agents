import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1
import Mathlib

open scoped BigOperators

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R1
-- Credit: @BeardMatt
-- Every non-Mersenne Y-rough shift has a support child in S.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1.H1 := by
  intro c hc _ Y hYc a S b u ha hsub hS hbal t ht hodd hrough
  have htprime : t.Prime := (hS t ht).1
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have htne2 : t ≠ 2 := by omega
  have h2dvd : 2 ∣ 1 + t := (htprime.odd_of_ne_two htne2).one_add.two_dvd
  have hpos : 1 + t ≠ 0 := by omega
  obtain ⟨v, hvprime, hvord⟩ := Nat.exists_prime_and_dvd hodd
  have hv1 : v ∣ 1 + t := dvd_trans hvord (Nat.ordCompl_dvd (1 + t) 2)
  have hvne : v ≠ 2 := by
    intro hv2
    exact (Nat.not_dvd_ordCompl Nat.prime_two hpos) (hv2 ▸ hvord)
  have hYv : Y < v := by
    by_contra hle
    have hvY : v ≤ Y := Nat.le_of_not_lt hle
    have hv3 : 3 ≤ v := by
      have hv2le : 2 ≤ v := hvprime.two_le
      omega
    exact hrough ⟨v, Finset.mem_Icc.mpr ⟨hv3, hvY⟩, hvprime, hv1⟩
  have hcomplPos : 0 < ordCompl[2] (1 + t) := Nat.ordCompl_pos 2 hpos
  have hvle : v ≤ ordCompl[2] (1 + t) := Nat.le_of_dvd hcomplPos hvord
  have hprojDvd : 2 ∣ ordProj[2] (1 + t) := Nat.dvd_ordProj_of_dvd hpos Nat.prime_two h2dvd
  have hprojLe : 2 ≤ ordProj[2] (1 + t) := Nat.le_of_dvd (Nat.ordProj_pos (1 + t) 2) hprojDvd
  have h2v : 2 * v ≤ 1 + t :=
    calc
      2 * v ≤ 2 * ordCompl[2] (1 + t) := Nat.mul_le_mul_left 2 hvle
      _ ≤ ordProj[2] (1 + t) * ordCompl[2] (1 + t) := Nat.mul_le_mul_right _ hprojLe
      _ = 1 + t := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
  have hdiv1 : v ∣ ∏ q ∈ S, (1 + q) :=
    dvd_trans hv1 (Finset.dvd_prod_of_mem (fun q => 1 + q) ht)
  have hdivL : v ∣ u * ∏ q ∈ S, (1 + q) := hdiv1.mul_left u
  have hdivR : v ∣ 2 * b * ∏ q ∈ S, q := hbal ▸ hdivL
  rw [Nat.mul_assoc] at hdivR
  have hnot2 : ¬ v ∣ 2 := by
    intro hd
    exact hvne ((Nat.prime_dvd_prime_iff_eq hvprime Nat.prime_two).1 hd)
  have hrest : v ∣ b * ∏ q ∈ S, q := Or.resolve_left ((hvprime.dvd_mul).1 hdivR) hnot2
  have hvS : v ∈ S := by
    rcases (hvprime.dvd_mul).1 hrest with hvb | hvprod
    · change v ∣ 2 ^ a * c at hvb
      have hcop : Nat.Coprime v (2 ^ a) :=
        (Nat.coprime_pow_right_iff (by omega : 0 < a) v 2).2
          ((Nat.coprime_primes hvprime Nat.prime_two).2 hvne)
      have hvc : v ∣ c := (hcop.dvd_mul_left).1 hvb
      have hcpos : 0 < c := hc.pos
      have hvY : v ≤ Y := (Nat.le_of_dvd hcpos hvc).trans hYc
      omega
    · obtain ⟨q, hqS, hqv⟩ := hvprime.prime.exists_mem_finset_dvd hvprod
      have hqprime : q.Prime := (hS q hqS).1
      have heq : v = q := (Nat.prime_dvd_prime_iff_eq hvprime hqprime).1 hqv
      exact heq.symm ▸ hqS
  exact ⟨v, hvS, hYv, hv1, h2v⟩
