import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2
import Mathlib

/-!
# Remaining odd-prime signatures of Beal: repeated-prime vs distinct-prime decomposition

Reduction BealConjecture.beal_conjecture.R1.H1.R2.H4.R1 of step
BealConjecture.beal_conjecture.R1.H1.R2.H4.

Decomposes every remaining odd-prime signature A ^ x + B ^ y = C ^ z (excluding (p,p,p),
(p,p,3), and (3,3,p)):
- H1 proves unconditionally for any coprime positive solution A ^ x + B ^ y = C ^ z with
  odd prime exponents: pairwise coprimality (A.Coprime C, B.Coprime C), exact parity
  partition with 2-adic valuation and mod-8 congruence, and mod-32 congruence when
  5 <= x, y, z.
- H2 unifies all three repeated-prime orientations (x = y, x = z, y = z) into the signed
  distinct-prime equation a ^ p + b ^ p != c ^ r over Z for primes p, r >= 5 with p != r.
- H3 isolates distinct odd-prime signatures with one exponent equal to 3, carrying the
  proven coprimality and mod-8 obstructions.
- H4 isolates distinct prime signatures with 5 <= x, y, z, carrying the proven coprimality
  and mod-32 obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1

/-- Unconditional pairwise coprimality, parity partition, and 2-adic mod-8 / mod-32
obstructions for coprime positive odd-prime Beal equations A ^ x + B ^ y = C ^ z. -/
def H1 : Prop :=
  ∀ {A B C x y z : ℕ}, 0 < A → 0 < B → 0 < C → A.Coprime B →
    (2 < x ∧ x.Prime) → (2 < y ∧ y.Prime) → (2 < z ∧ z.Prime) →
    A ^ x + B ^ y = C ^ z →
    A.Coprime C ∧ B.Coprime C ∧
    ((2 ∣ A ∧ Odd B ∧ Odd C ∧ 2 ^ x ∣ A ^ x ∧ B ^ y % 8 = C ^ z % 8) ∨
     (Odd A ∧ 2 ∣ B ∧ Odd C ∧ 2 ^ y ∣ B ^ y ∧ A ^ x % 8 = C ^ z % 8) ∨
     (Odd A ∧ Odd B ∧ 2 ∣ C ∧ 2 ^ z ∣ C ^ z ∧ (A ^ x + B ^ y) % 8 = 0)) ∧
    (5 ≤ x → 5 ≤ y → 5 ≤ z →
      (2 ∣ A ∧ B ^ y % 32 = C ^ z % 32) ∨
      (2 ∣ B ∧ A ^ x % 32 = C ^ z % 32) ∨
      (2 ∣ C ∧ (A ^ x + B ^ y) % 32 = 0))

/-- All repeated-prime orientations (p, p, r) unified over Z for distinct primes p, r >= 5. -/
def H2 : Prop :=
  ∀ (p r : ℕ) (a b c : ℤ), p.Prime → 5 ≤ p → r.Prime → 5 ≤ r → p ≠ r →
    a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a ^ p + b ^ p ≠ c ^ r

/-- Distinct odd-prime signatures with one exponent equal to 3 and proven mod-8 obstructions. -/
def H3 : Prop :=
  ∀ {A B C x y z : ℕ}, 0 < A → 0 < B → 0 < C →
    A.Coprime B → A.Coprime C → B.Coprime C →
    (2 < x ∧ x.Prime) → (2 < y ∧ y.Prime) → (2 < z ∧ z.Prime) →
    x ≠ y → x ≠ z → y ≠ z → (x = 3 ∨ y = 3 ∨ z = 3) →
    ((2 ∣ A ∧ Odd B ∧ Odd C ∧ 2 ^ x ∣ A ^ x ∧ B ^ y % 8 = C ^ z % 8) ∨
     (Odd A ∧ 2 ∣ B ∧ Odd C ∧ 2 ^ y ∣ B ^ y ∧ A ^ x % 8 = C ^ z % 8) ∨
     (Odd A ∧ Odd B ∧ 2 ∣ C ∧ 2 ^ z ∣ C ^ z ∧ (A ^ x + B ^ y) % 8 = 0)) →
    A ^ x + B ^ y ≠ C ^ z

/-- Distinct prime signatures with 5 <= x, y, z and proven mod-32 obstructions. -/
def H4 : Prop :=
  ∀ {A B C x y z : ℕ}, 0 < A → 0 < B → 0 < C →
    A.Coprime B → A.Coprime C → B.Coprime C →
    x.Prime → y.Prime → z.Prime → 5 ≤ x → 5 ≤ y → 5 ≤ z →
    x ≠ y → x ≠ z → y ≠ z →
    ((2 ∣ A ∧ B ^ y % 32 = C ^ z % 32) ∨
     (2 ∣ B ∧ A ^ x % 32 = C ^ z % 32) ∨
     (2 ∣ C ∧ (A ^ x + B ^ y) % 32 = 0)) →
    A ^ x + B ^ y ≠ C ^ z

private lemma five_le_of_odd_prime_ne_three {p : ℕ} (hp2 : 2 < p) (hp : p.Prime) (h3 : p ≠ 3) :
    5 ≤ p := by
  by_contra hlt
  have h4 : p = 4 := by omega
  rw [h4] at hp
  exact absurd hp (by decide)

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2.H4 := by
  intro h1 h2 h3 h4 A B C x y z hA hB hC hx hy hz hxy_excl hxz_excl hyz_excl heq
  by_contra hnop
  have hApos : 0 < A := Nat.pos_of_ne_zero hA
  have hBpos : 0 < B := Nat.pos_of_ne_zero hB
  have hCpos : 0 < C := Nat.pos_of_ne_zero hC
  have hAB : A.Coprime B := by
    apply Nat.coprime_of_dvd
    intro p hp hpA hpB
    have hpCz : p ∣ C ^ z := by
      rw [← heq]
      exact dvd_add (dvd_pow hpA (by omega)) (dvd_pow hpB (by omega))
    exact hnop ⟨p, hp, hpA, hpB, hp.dvd_of_dvd_pow hpCz⟩
  obtain ⟨hAC, hBC, hpar8, hpar32⟩ := h1 hApos hBpos hCpos hAB hx hy hz heq
  by_cases hxy : x = y
  · subst hxy
    have hx3 : x ≠ 3 := fun h => hxy_excl ⟨rfl, Or.inr (Or.inr h)⟩
    have hz3 : z ≠ 3 := fun h => hxy_excl ⟨rfl, Or.inr (Or.inl h)⟩
    have hxz : x ≠ z := fun h => hxy_excl ⟨rfl, Or.inl h.symm⟩
    have hx5 := five_le_of_odd_prime_ne_three hx.1 hx.2 hx3
    have hz5 := five_le_of_odd_prime_ne_three hz.1 hz.2 hz3
    have hABZ : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hAB
    have heqZ : (A : ℤ) ^ x + (B : ℤ) ^ x = (C : ℤ) ^ z := by exact_mod_cast heq
    exact h2 x z (A : ℤ) (B : ℤ) (C : ℤ) hx.2 hx5 hz.2 hz5 hxz (by omega) (by omega) (by omega) hABZ heqZ
  · by_cases hxz : x = z
    · subst hxz
      have hx3 : x ≠ 3 := fun h => hxz_excl ⟨rfl, Or.inr h⟩
      have hy3 : y ≠ 3 := fun h => hxz_excl ⟨rfl, Or.inl h⟩
      have hx5 := five_le_of_odd_prime_ne_three hx.1 hx.2 hx3
      have hy5 := five_le_of_odd_prime_ne_three hy.1 hy.2 hy3
      have hCAZ : IsCoprime (C : ℤ) (-(A : ℤ)) := (Nat.isCoprime_iff_coprime.mpr hAC.symm).neg_right
      have hx_odd : Odd x := hx.2.odd_of_ne_two (by omega)
      have heqZ : (C : ℤ) ^ x + (-(A : ℤ)) ^ x = (B : ℤ) ^ y := by
        rw [hx_odd.neg_pow]
        have hnatZ : (A : ℤ) ^ x + (B : ℤ) ^ y = (C : ℤ) ^ x := by exact_mod_cast heq
        linarith
      exact h2 x y (C : ℤ) (-(A : ℤ)) (B : ℤ) hx.2 hx5 hy.2 hy5 hxy (by omega) (by omega) (by omega) hCAZ heqZ
    · by_cases hyz : y = z
      · subst hyz
        have hy3 : y ≠ 3 := fun h => hyz_excl ⟨rfl, Or.inr h⟩
        have hx3 : x ≠ 3 := fun h => hyz_excl ⟨rfl, Or.inl h⟩
        have hy5 := five_le_of_odd_prime_ne_three hy.1 hy.2 hy3
        have hx5 := five_le_of_odd_prime_ne_three hx.1 hx.2 hx3
        have hCBZ : IsCoprime (C : ℤ) (-(B : ℤ)) := (Nat.isCoprime_iff_coprime.mpr hBC.symm).neg_right
        have hy_odd : Odd y := hy.2.odd_of_ne_two (by omega)
        have heqZ : (C : ℤ) ^ y + (-(B : ℤ)) ^ y = (A : ℤ) ^ x := by
          rw [hy_odd.neg_pow]
          have hnatZ : (A : ℤ) ^ x + (B : ℤ) ^ y = (C : ℤ) ^ y := by exact_mod_cast heq
          linarith
        exact h2 y x (C : ℤ) (-(B : ℤ)) (A : ℤ) hy.2 hy5 hx.2 hx5 (Ne.symm hxy) (by omega) (by omega) (by omega) hCBZ heqZ
      · by_cases hthree : x = 3 ∨ y = 3 ∨ z = 3
        · exact h3 hApos hBpos hCpos hAB hAC hBC hx hy hz hxy hxz hyz hthree hpar8 heq
        · push Not at hthree
          have hx5 := five_le_of_odd_prime_ne_three hx.1 hx.2 hthree.1
          have hy5 := five_le_of_odd_prime_ne_three hy.1 hy.2 hthree.2.1
          have hz5 := five_le_of_odd_prime_ne_three hz.1 hz.2 hthree.2.2
          exact h4 hApos hBpos hCpos hAB hAC hBC hx.2 hy.2 hz.2 hx5 hy5 hz5 hxy hxz hyz
            (hpar32 hx5 hy5 hz5) heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1
