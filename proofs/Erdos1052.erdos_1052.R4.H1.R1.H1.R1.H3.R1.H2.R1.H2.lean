import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.Helpers

theorem pow_one_iff2 (r m : ℕ) :
    (2 : ZMod r)^m = 1 ↔ r ∣ 2^m-1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

theorem order_dvd_mersenne (p d : ℕ) (ho : orderOf (2 : ZMod p) = d) :
    p ∣ 2 ^ d - 1 := by
  apply (pow_one_iff2 p d).mp
  rw [← ho]
  exact pow_orderOf_eq_one (2 : ZMod p)

theorem coprime_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) : IsRelPrime p q :=
  Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hp hq).mpr hpq)

theorem product_dvd_mersenne (C d : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ orderOf (2 : ZMod p) = d ∧ 2 ^ d ≤ p ^ C) :
    ∏ p ∈ S, p ∣ 2 ^ d - 1 := by
  classical
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact coprime_primes (hS p (by simpa using hp)).1 (hS q (by simpa using hq)).1 hpq
  · intro p hp
    exact order_dvd_mersenne p d (hS p hp).2.1

theorem prod_le_of_prod_dvd {S : Finset ℕ} {A : ℕ}
    (hpos : ∀ p ∈ S, 0 < p) (hdiv : ∏ p ∈ S, p ∣ A) (hA : 0 < A) : ∏ p ∈ S, p ≤ A := by
  classical
  obtain ⟨k, hk⟩ := hdiv
  have hprod_pos : 0 < ∏ p ∈ S, p := by
    apply Finset.prod_pos
    intro p hp
    exact hpos p hp
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst k
    simp at hk
    omega
  rw [hk]
  exact Nat.le_mul_of_pos_right _ hkpos

theorem prod_le_pow_card (C d : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ orderOf (2 : ZMod p) = d ∧ 2 ^ d ≤ p ^ C) :
    2 ^ (d * S.card) ≤ (∏ p ∈ S, p) ^ C := by
  classical
  have h1 : ∏ p ∈ S, 2 ^ d ≤ ∏ p ∈ S, p ^ C := by
    apply Finset.prod_le_prod
    · intro p hp
      positivity
    · intro p hp
      exact (hS p hp).2.2
  have hc : ∏ p ∈ S, 2 ^ d = (2 ^ d) ^ S.card := by simp
  rw [hc, Finset.prod_pow] at h1
  simpa [← pow_mul, mul_comm] using h1

theorem card_le_C (C d : ℕ) (hd : 0 < d) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ orderOf (2 : ZMod p) = d ∧ 2 ^ d ≤ p ^ C) :
    S.card ≤ C := by
  classical
  by_cases hC : C = 0
  · subst C
    simp only [pow_zero] at hS
    have hpow : 2 ≤ 2 ^ d := by
      calc 2 ^ d ≥ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hd
           _ = 2 := by norm_num
    have hcard0 : S.card = 0 := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      have hbad := (hS p hp).2.2
      omega
    omega
  have hCpos : 0 < C := Nat.pos_of_ne_zero hC
  have hMpos : 0 < 2 ^ d - 1 := by
    have hpow : 2 ≤ 2 ^ d := by
      calc 2 ^ d ≥ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hd
           _ = 2 := by norm_num
    omega
  have hprod_le : ∏ p ∈ S, p ≤ 2 ^ d - 1 :=
    prod_le_of_prod_dvd (fun p hp => (hS p hp).1.pos)
      (product_dvd_mersenne C d S hS) hMpos
  have hltM : 2 ^ d - 1 < 2 ^ d := by omega
  have hsmall : (∏ p ∈ S, p) ^ C ≤ (2 ^ d - 1) ^ C :=
    Nat.pow_le_pow_left hprod_le C
  have hMpow : (2 ^ d - 1) ^ C < (2 ^ d) ^ C := by
    exact Nat.pow_lt_pow_left hltM (Nat.ne_of_gt hCpos)
  have hlarge : 2 ^ (d * S.card) ≤ (∏ p ∈ S, p) ^ C :=
    prod_le_pow_card C d S hS
  have hfinal : 2 ^ (d * S.card) < (2 ^ d) ^ C :=
    lt_of_le_of_lt (hlarge.trans hsmall) hMpow
  rw [← pow_mul] at hfinal
  have hexp : d * S.card < d * C :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hfinal
  exact (Nat.mul_lt_mul_left hd).mp hexp |>.le

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R1.H2
  exact OMA.Helpers.card_le_C