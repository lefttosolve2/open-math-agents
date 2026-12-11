import OMAReductions.R_Hadamard_HadamardConjecture_R2_H1_R1
import Mathlib

/-
For the product of two odd multipliers, Paley I and II cover the standard
prime-power orders. If the product itself is a prime power, Miyamoto also
constructs the product order from a Hadamard matrix one below the field size.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R2_H1_R1_H2_R1

open OMA.R_Hadamard_HadamardConjecture_R2

private theorem product_order_paley {q : ℕ} (hq : Odd q)
    (h : IsPrimePow (4 * q - 1) ∨ IsPrimePow (2 * q - 1)) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * q) M := by
  have hpos := hq.pos
  have hodd := Nat.odd_iff.mp hq
  rcases h with hI | hII
  · have hM := hadPrime_of_hadOrder (hadOrder_paleyI_primePow (4 * q - 1) hI (by omega))
    rwa [show 4 * q - 1 + 1 = 4 * q by omega] at hM
  · have hM := hadPrime_of_hadOrder (hadOrder_paleyII_primePow (2 * q - 1) hII (by omega))
    rwa [show 2 * (2 * q - 1 + 1) = 4 * q by omega] at hM

private theorem product_order_miyamoto {q : ℕ} (hq : Odd q) (hpow : IsPrimePow q)
    (hprev : ∃ M, Hadamard.IsHadamard' (n := q - 1) M) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * q) M := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hpow
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    exact Nat.not_odd_iff_even.mpr ((even_two : Even (2 : ℕ)).pow_of_ne_zero hk.ne') hq
  have hchar : ringChar (GaloisField p k) ≠ 2 := by
    rw [ringChar.eq_iff.mpr (inferInstance : CharP (GaloisField p k) p)]
    exact hp2
  rw [← hcard] at hprev ⊢
  exact hadPrime_of_hadOrder (hadOrder_miyamoto hchar (hadOrder_of_hadPrime hprev))

/-- Prime-power products outside Paley's two families and without a Miyamoto predecessor. -/
def H1 : Prop :=
  ∀ a b : ℕ, Odd a → Odd b → 3 ≤ a → a ≤ b →
    IsPrimePow (a * b) → ¬ IsPrimePow (4 * (a * b) - 1) → ¬ IsPrimePow (2 * (a * b) - 1) →
    (¬ ∃ M, Hadamard.IsHadamard' (n := a * b - 1) M) →
    (∃ M : Matrix (Fin (4 * a)) (Fin (4 * a)) ℝ, Hadamard.IsHadamard' M ∧
      (∀ i j : Fin (4 * a), i.val = 0 → M i j = 1) ∧
      (∀ i j : Fin (4 * a), j.val = 0 → M i j = 1)) →
    (∃ M : Matrix (Fin (4 * b)) (Fin (4 * b)) ℝ, Hadamard.IsHadamard' M ∧
      (∀ i j : Fin (4 * b), i.val = 0 → M i j = 1) ∧
      (∀ i j : Fin (4 * b), j.val = 0 → M i j = 1)) →
    ∃ M, Hadamard.IsHadamard' (n := 4 * (a * b)) M

/-- Products with at least two distinct prime factors outside Paley's two families. -/
def H2 : Prop :=
  ∀ a b : ℕ, Odd a → Odd b → 3 ≤ a → a ≤ b →
    ¬ IsPrimePow (a * b) → ¬ IsPrimePow (4 * (a * b) - 1) → ¬ IsPrimePow (2 * (a * b) - 1) →
    (∃ M : Matrix (Fin (4 * a)) (Fin (4 * a)) ℝ, Hadamard.IsHadamard' M ∧
      (∀ i j : Fin (4 * a), i.val = 0 → M i j = 1) ∧
      (∀ i j : Fin (4 * a), j.val = 0 → M i j = 1)) →
    (∃ M : Matrix (Fin (4 * b)) (Fin (4 * b)) ℝ, Hadamard.IsHadamard' M ∧
      (∀ i j : Fin (4 * b), i.val = 0 → M i j = 1) ∧
      (∀ i j : Fin (4 * b), j.val = 0 → M i j = 1)) →
    ∃ M, Hadamard.IsHadamard' (n := 4 * (a * b)) M

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2_H1_R1.H2 := by
  intro hpow hnotpow a b ha hb hmin hle hA hB
  have hab : Odd (a * b) := ha.mul hb
  by_cases hI : IsPrimePow (4 * (a * b) - 1)
  · exact product_order_paley hab (Or.inl hI)
  by_cases hII : IsPrimePow (2 * (a * b) - 1)
  · exact product_order_paley hab (Or.inr hII)
  by_cases hprod : IsPrimePow (a * b)
  · by_cases hprev : ∃ M, Hadamard.IsHadamard' (n := a * b - 1) M
    · exact product_order_miyamoto hab hprod hprev
    · exact hpow a b ha hb hmin hle hprod hI hII hprev hA hB
  · exact hnotpow a b ha hb hmin hle hprod hI hII hA hB

end OMA.R_Hadamard_HadamardConjecture_R2_H1_R1_H2_R1
