import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H2.R1.H2.R1.H2: the primes of S all divide 2^d - 1,
-- so their product is below 2^d, while each p^k exceeds 2^d.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k d hk hd S hS
  by_contra hcon
  push_neg at hcon
  have hdvd : ∀ p ∈ S, p ∣ 2 ^ d - 1 := by
    intro p hp
    obtain ⟨hpr, hord, -⟩ := hS p hp
    haveI : NeZero p := ⟨hpr.ne_zero⟩
    have h1 : (2 : ZMod p) ^ d = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [h1, sub_self]
  have hprod : (∏ p ∈ S, p) ∣ 2 ^ d - 1 :=
    Finset.prod_primes_dvd _ (fun p hp => (hS p hp).1.prime) hdvd
  have hpos : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  have hle : (∏ p ∈ S, p) ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos hprod
  have hlow : (2 ^ d) ^ S.card ≤ (∏ p ∈ S, p) ^ k := by
    rw [← Finset.prod_pow]
    exact Finset.pow_card_le_prod _ _ _ (fun p hp => (hS p hp).2.2.le)
  have h2 : (∏ p ∈ S, p) ^ k ≤ (2 ^ d - 1) ^ k := Nat.pow_le_pow_left hle k
  have h3 : (2 ^ d - 1) ^ k < (2 ^ d) ^ k :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have h4 : (2 ^ d) ^ k ≤ (2 ^ d) ^ S.card :=
    Nat.pow_le_pow_right (by positivity) hcon.le
  omega
