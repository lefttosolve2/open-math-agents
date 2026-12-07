import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1
import Mathlib

-- Credit: @Cylonyx

/-!
When the output has two distinct prime factors, the nonunit summands each
supply another odd prime. Separate the unit-summand case, where that support
argument applies to only one summand.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2

private theorem odd_prime_dvd {n : ℕ} (hn : 1 < n)
    (hpow : ¬ ∃ j : ℕ, 0 < j ∧ n = 2 ^ j) : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ Odd q := by
  rcases n.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨j, hj⟩ | h
  · have hj0 : 0 < j := by
      by_contra! h
      have hz : j = 0 := by omega
      simp [hz] at hj
      omega
    exact False.elim (hpow ⟨j, hj0, hj⟩)
  · exact h

private theorem coprime_output_left {a b c x y z : ℕ} (hx : x ≠ 0) (hz : z ≠ 0)
    (hab : a.Coprime b) (he : a ^ x + b ^ y = c ^ z) : a.Coprime c := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpc
  have hsum : p ∣ a ^ x + b ^ y := he ▸ dvd_pow hpc hz
  have hpb := hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpa hx)).mp hsum)
  exact (hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hpa)) hpb

/-- One summand is one, and the other base has an odd prime divisor. -/
def H1 : Prop :=
  ∀ {a c x z p q : ℕ}, 1 < a → p * q ≤ c → 2 < x → 2 < z → a.Coprime c →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p * q ∣ c →
    (∃ l : ℕ, l.Prime ∧ Odd l ∧ l ∣ a ∧ ¬ l ∣ c) →
    a ^ x + 1 ≠ c ^ z

/-- Each nonunit summand has an odd prime divisor outside the output support. -/
def H2 : Prop :=
  ∀ {a b c x y z p q : ℕ}, 1 < a → 1 < b → p * q ≤ c →
    2 < x → 2 < y → 2 < z → a.Coprime b → a.Coprime c → b.Coprime c →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p * q ∣ c →
    (∃ l m : ℕ, l.Prime ∧ m.Prime ∧ Odd l ∧ Odd m ∧ l ∣ a ∧ m ∣ b ∧
      l ≠ m ∧ ¬ l ∣ c ∧ ¬ m ∣ c) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1.H1 := by
  intro hunit hnonunit a b c x y z p q ha hb hc hx hy hz hab ha2 hb2 hp hq hpq hpc hqc he
  have hdvd := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpc hqc
  have hbound := Nat.le_of_dvd hc hdvd
  have hsmall : 2 < c :=
    lt_of_lt_of_le (by decide : 2 < 2 * 2)
      ((Nat.mul_le_mul hp.two_le hq.two_le).trans hbound)
  have he_swap : b ^ y + a ^ x = c ^ z := (Nat.add_comm _ _).trans he
  have hac := coprime_output_left (by omega) (by omega) hab he
  have hbc := coprime_output_left (by omega) (by omega) hab.symm he_swap
  by_cases hb1 : b = 1
  · have ha1 : 1 < a := by
      by_contra! h
      have ha_eq : a = 1 := by omega
      have hcle : c ≤ c ^ z := Nat.le_self_pow (by omega) c
      simp [ha_eq, hb1] at he
      omega
    obtain ⟨l, hl, hla, hlo⟩ := odd_prime_dvd ha1 ha2
    have hlc := hl.coprime_iff_not_dvd.mp (hac.coprime_dvd_left hla)
    exact hunit ha1 hbound hx hz hac ha2 hp hq hpq hdvd ⟨l, hl, hlo, hla, hlc⟩
      (by simpa only [hb1, one_pow] using he)
  by_cases ha1 : a = 1
  · have hb_gt : 1 < b := by omega
    obtain ⟨m, hm, hmb, hmo⟩ := odd_prime_dvd hb_gt hb2
    have hmc := hm.coprime_iff_not_dvd.mp (hbc.coprime_dvd_left hmb)
    exact hunit hb_gt hbound hy hz hbc hb2 hp hq hpq hdvd ⟨m, hm, hmo, hmb, hmc⟩
      (by simpa only [ha1, one_pow] using he_swap)
  obtain ⟨l, hl, hla, hlo⟩ := odd_prime_dvd (by omega : 1 < a) ha2
  obtain ⟨m, hm, hmb, hmo⟩ := odd_prime_dvd (by omega : 1 < b) hb2
  have hlc := hl.coprime_iff_not_dvd.mp (hac.coprime_dvd_left hla)
  have hmc := hm.coprime_iff_not_dvd.mp (hbc.coprime_dvd_left hmb)
  have hlm : l ≠ m := by
    rintro rfl
    exact (hl.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hla)) hmb
  exact hnonunit (by omega) (by omega) hbound hx hy hz hab hac hbc ha2 hb2 hp hq hpq hdvd
    ⟨l, m, hl, hm, hlo, hmo, hla, hmb, hlm, hlc, hmc⟩ he

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2
