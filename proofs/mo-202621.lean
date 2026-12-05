import OMAStatements.S_mo_202621
import Mathlib

/-!
X 0 and X 1 are non-associated primes of the domain MvPolynomial (Fin 2) ℚ. From the syzygy
relations we get X 1 ∣ p * X 0 (resp. X 1 ^ 2 ∣ p * X 0 ^ 2), hence X 1 ∣ p (resp. X 1 ^ 2 ∣ p),
and cancelling gives q. The degree bound follows from p = r * X 1 ^ 2 with r ≠ 0.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  have hy : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := MvPolynomial.X_prime
  have hx0 : (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 := MvPolynomial.X_prime.ne_zero
  have hyx : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ X 0 := fun h =>
    absurd (MvPolynomial.X_dvd_X.mp h) (by decide)
  have hyx2 : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ X 0 ^ 2 := fun h => hyx (hy.dvd_of_dvd_pow h)
  have h1 : ∀ p q : MvPolynomial (Fin 2) ℚ, p * X 0 ^ 2 + q * (X 0 * X 1) = 0 ↔
      ∃ r : MvPolynomial (Fin 2) ℚ, p = r * X 1 ∧ q = -(r * X 0) := by
    intro p q
    constructor
    · intro h
      have e : (X 0 : MvPolynomial (Fin 2) ℚ) * (p * X 0 + q * X 1) = 0 := by
        linear_combination h
      have e2 := (mul_eq_zero.mp e).resolve_left hx0
      have hd : (X 1 : MvPolynomial (Fin 2) ℚ) ∣ p * X 0 := ⟨-q, by linear_combination e2⟩
      obtain ⟨r, hr⟩ := (hy.dvd_or_dvd hd).resolve_right hyx
      subst hr
      refine ⟨r, by ring, ?_⟩
      have e3 : (X 1 : MvPolynomial (Fin 2) ℚ) * (q + r * X 0) = 0 := by linear_combination e2
      linear_combination (mul_eq_zero.mp e3).resolve_left hy.ne_zero
    · rintro ⟨r, rfl, rfl⟩
      ring
  have h2 : ∀ p q : MvPolynomial (Fin 2) ℚ, p * X 0 ^ 2 + q * X 1 ^ 2 = 0 ↔
      ∃ r : MvPolynomial (Fin 2) ℚ, p = r * X 1 ^ 2 ∧ q = -(r * X 0 ^ 2) := by
    intro p q
    constructor
    · intro h
      have hd : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 ∣ p * X 0 ^ 2 :=
        ⟨-q, by linear_combination h⟩
      obtain ⟨r, hr⟩ := hy.pow_dvd_of_dvd_mul_right 2 hyx2 hd
      subst hr
      refine ⟨r, by ring, ?_⟩
      have e3 : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 * (q + r * X 0 ^ 2) = 0 := by
        linear_combination h
      linear_combination (mul_eq_zero.mp e3).resolve_left (pow_ne_zero 2 hy.ne_zero)
    · rintro ⟨r, rfl, rfl⟩
      ring
  refine ⟨h1, h2, ⟨X 1, -X 0, hy.ne_zero, totalDegree_X _, ?_, by ring⟩, ?_⟩
  · rw [totalDegree_neg, totalDegree_X]
  · intro p q hp h
    obtain ⟨r, rfl, -⟩ := (h2 p q).mp h
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hp
    rw [totalDegree_mul_of_isDomain hr0 (pow_ne_zero 2 hy.ne_zero), totalDegree_X_pow]
    omega
