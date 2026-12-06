import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1
import Mathlib.NumberTheory.SumTwoSquares

-- Credit: @Cylonyx

/-!
# Odd prime-power output by unit bases and exponent gcd

The nonunit summands contribute distinct prime divisors, both different from the
output prime. If the exponent gcd is even, the left side is a primitive sum of
two squares, which restricts the output prime to 1 modulo 4.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1

/-- A unit summand, with the other base interchanged if necessary. -/
def H1 : Prop :=
  ∀ {b x y p k t : ℕ}, 2 ≤ b → 2 < x → 2 < y → 2 < k →
    (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) → 2 < p → p.Prime →
    Nat.gcd x y = 2 ^ t → 1 + b ^ y ≠ p ^ k

/-- Nonunit bases with coprime exponents and at least three base primes. -/
def H2 : Prop :=
  ∀ {a b x y p k : ℕ}, 2 ≤ a → 2 ≤ b → 2 < x → 2 < y → 2 < k →
    a.Coprime b → (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) →
    (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) → 2 < p → p.Prime →
    x.Coprime y → (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ∣ a ∧ r ∣ b ∧
      q ≠ r ∧ q ≠ p ∧ r ≠ p) → a ^ x + b ^ y ≠ p ^ k

/-- Nonunit bases with an even exponent gcd and prime output base 1 modulo 4. -/
def H3 : Prop :=
  ∀ {a b x y p k t : ℕ}, 2 ≤ a → 2 ≤ b → 2 < x → 2 < y → 2 < k →
    a.Coprime b → (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) →
    (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) → 2 < p → p.Prime →
    Nat.gcd x y = 2 ^ t → 0 < t → p % 4 = 1 →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ∣ a ∧ r ∣ b ∧
      q ≠ r ∧ q ≠ p ∧ r ≠ p) → a ^ x + b ^ y ≠ p ^ k

private theorem no_output_prime_dvd {a b x y p k : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hk : k ≠ 0) (hab : a.Coprime b)
    (heq : a ^ x + b ^ y = p ^ k) : ¬ p ∣ a := by
  intro hpa
  have hsum : p ∣ a ^ x + b ^ y := by
    rw [heq]
    exact dvd_pow (dvd_refl p) hk
  have hpb := hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpa hx)).mp hsum)
  exact (hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hpa)) hpb

private theorem prime_mod_four_of_even_exponents {a b x y p k : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hk : k ≠ 0) (hab : a.Coprime b)
    (hx : 2 ∣ x) (hy : 2 ∣ y) (heq : a ^ x + b ^ y = p ^ k) : p % 4 = 1 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hsquares : p ^ k = (a ^ u) ^ 2 + (b ^ v) ^ 2 := by
    simpa only [← pow_mul, Nat.mul_comm u 2, Nat.mul_comm v 2] using heq.symm
  have hsq := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime hsquares (hab.pow u v)
  let : Fact p.Prime := ⟨hp⟩
  have hmod := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp
    (ZMod.isSquare_neg_one_of_dvd (dvd_pow (dvd_refl p) hk) hsq)
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  omega

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 h3 a b x y p k t ha hb hx hy hk hab ha2 hb2 hp2 hp hgcd heq
  by_cases hau : a = 1
  · subst a
    have hb' : 2 ≤ b := by
      by_contra! h
      have : b = 1 := by omega
      subst b
      have hp_le : p ≤ p ^ k := le_self_pow₀ (by omega : 1 ≤ p) (by omega : k ≠ 0)
      simp at heq
      omega
    exact h1 hb' hx hy hk hb2 hp2 hp hgcd (by simpa using heq)
  by_cases hbu : b = 1
  · subst b
    rw [Nat.gcd_comm] at hgcd
    exact h1 (by omega : 2 ≤ a) hy hx hk ha2 hp2 hp hgcd
      (by simpa [add_comm] using heq)
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd hau
  obtain ⟨r, hr, hrb⟩ := Nat.exists_prime_and_dvd hbu
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hpa := no_output_prime_dvd hp hx0 hk0 hab heq
  have heq_swap : b ^ y + a ^ x = p ^ k := (Nat.add_comm _ _).trans heq
  have hpb := no_output_prime_dvd hp hy0 hk0 hab.symm heq_swap
  have hqr : q ≠ r := by
    rintro rfl
    exact (hq.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hqa)) hrb
  have hsupport : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ∣ a ∧ r ∣ b ∧
      q ≠ r ∧ q ≠ p ∧ r ≠ p :=
    ⟨q, r, hq, hr, hqa, hrb, hqr, fun h => hpa (h ▸ hqa), fun h => hpb (h ▸ hrb)⟩
  cases t with
  | zero =>
    exact h2 (by omega : 2 ≤ a) (by omega : 2 ≤ b) hx hy hk hab ha2 hb2 hp2 hp
      (by simpa [Nat.Coprime] using hgcd) hsupport heq
  | succ t =>
    have htwo : 2 ∣ Nat.gcd x y := by
      rw [hgcd, pow_succ]
      exact Nat.dvd_mul_left 2 (2 ^ t)
    have hp4 := prime_mod_four_of_even_exponents hp hp2 hk0 hab
      (htwo.trans (Nat.gcd_dvd_left x y)) (htwo.trans (Nat.gcd_dvd_right x y)) heq
    exact h3 (by omega : 2 ≤ a) (by omega : 2 ≤ b) hx hy hk hab ha2 hb2 hp2 hp
      hgcd (Nat.succ_pos t) hp4 hsupport heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
