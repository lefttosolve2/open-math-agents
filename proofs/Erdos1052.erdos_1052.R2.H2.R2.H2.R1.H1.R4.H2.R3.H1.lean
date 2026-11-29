import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4_H2_R3
import Mathlib

/-! Primes outside `2 ^ a * c` that restore the unitary product contribute at least
one factor of `2` each, and two when they are `3` mod `4`. -/

open Finset Nat

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4_H2_R3.H1 := by
  intro c a S hc ha hS hEq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpodd : ∀ p ∈ S, Odd p := by
    intro p hp
    have hp2 : p ≠ 2 := by
      intro h
      have : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c
      exact (hS p hp).2 (h ▸ this)
    exact (hS p hp).1.odd_of_ne_two hp2
  have hval : ∀ T : Finset ℕ, (∀ p ∈ T, Odd p) →
      padicValNat 2 (∏ p ∈ T, (1 + p)) = ∑ p ∈ T, padicValNat 2 (1 + p) := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp
    | insert p T hp ih =>
      intro hodd
      have h1 : 1 + p ≠ 0 := by omega
      have hT : ∏ q ∈ T, (1 + q) ≠ 0 := by
        apply prod_ne_zero_iff.mpr
        intro q hq
        omega
      rw [prod_insert hp, sum_insert hp, padicValNat.mul h1 hT]
      exact congrArg (padicValNat 2 (1 + p) + ·)
        (ih fun q hq => hodd q (mem_insert_of_mem hq))
  have hge1 : ∀ p, Odd p → 1 ≤ padicValNat 2 (1 + p) := by
    intro p hodd
    rcases hodd with ⟨k, hk⟩
    have h2 : 2 ∣ 1 + p := ⟨k + 1, by omega⟩
    have hpow : 2 ^ 1 ∣ 1 + p := by simpa using h2
    exact (pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) (by omega : 1 + p ≠ 0)).1 hpow
  have hge2 : ∀ p, p % 4 = 3 → 2 ≤ padicValNat 2 (1 + p) := by
    intro p h4
    have h4dvd : 4 ∣ 1 + p := by omega
    have hpow : 2 ^ 2 ∣ 1 + p := by simpa using h4dvd
    exact (pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) (by omega : 1 + p ≠ 0)).1 hpow
  have hsum : S.card + (S.filter (fun p => p % 4 = 3)).card ≤
      ∑ p ∈ S, padicValNat 2 (1 + p) := by
    classical
    have hterm : ∀ p ∈ S, (1 : ℕ) + (if p % 4 = 3 then 1 else 0) ≤ padicValNat 2 (1 + p) := by
      intro p hp
      by_cases h4 : p % 4 = 3
      · simpa [h4] using hge2 p h4
      · simpa [h4] using hge1 p (hpodd p hp)
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), Finset.sum_boole]
    simp
  let b : ℕ := 2 ^ a * c
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcodd : padicValNat 2 c = 0 :=
    padicValNat.eq_zero_of_not_dvd (Odd.not_two_dvd_nat hc)
  have hb : padicValNat 2 b = a := by
    have ha0 : 2 ^ a ≠ 0 := pow_ne_zero _ (by decide)
    change padicValNat 2 (2 ^ a * c) = a
    rw [padicValNat.mul ha0 hc0, padicValNat.pow, padicValNat_self, hcodd]
    omega
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hc0
  have hprod0 : ∏ p ∈ S, p ≠ 0 := by
    classical
    apply prod_ne_zero_iff.mpr
    intro p hp
    exact (hS p hp).1.ne_zero
  have hSodd : padicValNat 2 (∏ p ∈ S, p) = 0 := by
    have hzero : ∀ T : Finset ℕ, (∀ q ∈ T, Odd q) → padicValNat 2 (∏ q ∈ T, q) = 0 := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; simp
      | insert q T hq ih =>
        intro hodd
        have hq0 : q ≠ 0 := (hodd q (mem_insert_self _ _)).pos.ne'
        have hT0 : ∏ r ∈ T, r ≠ 0 := by
          apply prod_ne_zero_iff.mpr
          intro r hr
          exact (hodd r (mem_insert_of_mem hr)).pos.ne'
        rw [prod_insert hq, padicValNat.mul hq0 hT0,
          ih (fun r hr => hodd r (mem_insert_of_mem hr)), add_zero]
        exact padicValNat.eq_zero_of_not_dvd (hodd q (mem_insert_self _ _)).not_two_dvd_nat
    exact hzero S hpodd
  have hvR : padicValNat 2 (2 * b * ∏ p ∈ S, p) = a + 1 := by
    have h2b : padicValNat 2 (2 * b) = a + 1 := by
      rw [padicValNat.mul (by decide) hb0, padicValNat_self, hb]
      omega
    rw [padicValNat.mul (mul_ne_zero (by decide) hb0) hprod0, h2b, hSodd]
  let L : ℕ := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let Q : ℕ := ∏ p ∈ S, (1 + p)
  have hLQ : L * Q = 2 * b * ∏ p ∈ S, p := by
    simpa [b, L, Q] using hEq
  have hvQ : padicValNat 2 Q = ∑ p ∈ S, padicValNat 2 (1 + p) := hval S hpodd
  have hle : padicValNat 2 Q ≤ a + 1 := by
    have hL0 : L ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro p hp
      omega
    have hQ0 : Q ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro p hp
      omega
    have hv : padicValNat 2 (L * Q) = padicValNat 2 L + padicValNat 2 Q :=
      padicValNat.mul hL0 hQ0
    have : padicValNat 2 Q ≤ padicValNat 2 L + padicValNat 2 Q := Nat.le_add_left _ _
    rw [← hv, hLQ, hvR] at this
    exact this
  rw [hvQ] at hle
  simpa [add_comm] using hsum.trans hle
