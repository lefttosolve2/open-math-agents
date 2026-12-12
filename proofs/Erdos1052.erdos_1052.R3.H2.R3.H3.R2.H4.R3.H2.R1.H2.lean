import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1
import Mathlib

-- Credit: @ksepehr

/-!
# Exponents with a bounded prime support

Let L be any positive even multiple of the p−1 for all primes p ≤ B.
For a > 0, if the prime factors of 2^a+1 are at most B, then

    2^a+1 ∣ (2^L−1) a.

Indeed each such prime is odd, and we can apply the lifting formula to
(2^L)^a−1. The exponential on the left eventually exceeds the linear
quantity on the right. Taking L = (B+2)! avoids small exceptional B.
-/

namespace SmoothPlusOne

lemma smooth_divides {a L B : ℕ} (ha : 0 < a) (hl : 0 < L) (he : 2 ∣ L)
    (hm : ∀ p : ℕ, p.Prime → p ≤ B → p-1 ∣ L)
    (hs : ∀ p ∈ (2 ^ a + 1).primeFactors, p ≤ B) :
    2^a+1 ∣ (2^L-1)*a := by
  have hx : 1 < 2^L := Nat.one_lt_pow hl.ne' (by decide)
  have h₁ : 2^a+1 ≠ 0 := Nat.succ_ne_zero _
  have h₂ : 2^L-1 ≠ 0 := by omega
  have h₃ : (2^L)^a-1 ≠ 0 := by
    have := Nat.one_lt_pow ha.ne' hx
    omega
  have hd : 2^a+1 ∣ (2^L)^a-1 := by
    rw [← pow_mul, mul_comm L a,pow_mul]
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one (2^a) he)
    have h := Nat.pow_two_sub_pow_two (2^a) 1
    rw [one_pow] at h
    rw [h]
    exact dvd_mul_right _ _
  rw [← Nat.factorization_le_iff_dvd h₁ (mul_ne_zero h₂ ha.ne')]
  intro p
  by_cases hp : p.Prime
  case neg =>
    rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  by_cases hmemb : p ∣ 2^a+1
  case neg =>
    rw [Nat.factorization_eq_zero_of_not_dvd hmemb]
    exact Nat.zero_le _
  have hpn : ¬p ∣ 2 := fun h => hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow h ha.ne')).mp hmemb)
  have hodd := hp.odd_of_ne_two (fun h => hpn (by rw [h]))
  have hB := hs p (Nat.mem_primeFactors.mpr ⟨hp,hmemb,h₁⟩)
  have hmod : p ∣ 2^L-1 := by
    have hc := (hp.coprime_iff_not_dvd.mpr hpn).symm
    exact dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr (Nat.pow_card_sub_one_sub_one_mod_card hp hc))
      (Nat.pow_sub_one_dvd_pow_sub_one _ (hm p hp hB))
  have : Fact p.Prime := ⟨hp⟩
  have hval := padicValNat.pow_sub_pow hodd hx hmod
    (fun h => hpn (hp.dvd_of_dvd_pow h)) ha.ne'
  rw [one_pow] at hval
  have hle := (Nat.factorization_le_iff_dvd h₁ h₃).mpr hd p
  rw [Nat.factorization_mul h₂ ha.ne',Finsupp.add_apply,
    Nat.factorization_def _ hp,Nat.factorization_def _ hp,Nat.factorization_def _ hp]
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,hval] at hle
  exact hle

lemma square_le_two_pow (a : ℕ) (ha : 4 ≤ a) : a*a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

end SmoothPlusOne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1.H2 := by
  intro B
  let L := (B+2).factorial
  have hl : 0 < L := Nat.factorial_pos _
  have he : 2 ∣ L := Nat.dvd_factorial (by decide) (by omega)
  have hm : ∀ p : ℕ, p.Prime → p ≤ B → p-1 ∣ L := by
    intro p hp hB
    have := hp.two_le
    exact Nat.dvd_factorial (by omega) (by omega)
  apply (Set.finite_Iic (2^L+4)).subset
  intro a hs
  rw [Set.mem_Iic]
  by_cases h : 4 ≤ a
  · have ha : 0 < a := by omega
    have hd := SmoothPlusOne.smooth_divides ha hl he hm hs
    have hx : 1 < 2^L := Nat.one_lt_pow hl.ne' (by decide)
    have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hx) ha) hd
    have hsq := SmoothPlusOne.square_le_two_pow a h
    have hlt : a*a < a*(2^L-1) := by rw [mul_comm a (2^L-1)]; omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  · exact le_trans ((lt_of_not_ge h).le) (Nat.le_add_left 4 _)
