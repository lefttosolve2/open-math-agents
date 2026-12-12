import OMAReductions.R_mo_446494_R2

/-
Credit: @billylubanski
Advance the known 3-part denominator cutoff from 9 to 729.
Translate to an input where the sum of cubes is 4 modulo 9 and
clear denominators by 729D, with 3 ∤ D. Symmetric differences
at ±9 and ±3 constrain the first three coefficients. Comparing
degrees 4 and 6 twice, then degrees 6 and 9, eliminates the
remaining exceptional quadratic and cubic coefficients.
This permits the final comparison of degrees 1 and 3.
-/
namespace OMA.R_mo_446494_R2_H2_R1
open Polynomial

/-- The 3-part of every denominator divides 729. -/
def H1 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    (∀ i : Fin 4, ∀ j : ℕ, ¬ (3 ∣ ((729 : ℚ) * (α i).coeff j).den)) →
    ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ) →
    (3 : ℤ) ∣ P

/-- A coefficient has denominator divisible by 2187. -/
def H2 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    (∃ i : Fin 4, ∃ j : ℕ, 3 ∣ ((729 : ℚ) * (α i).coeff j).den) →
    ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ) →
    (3 : ℤ) ∣ P

theorem main : H1 → H2 → OMA.R_mo_446494_R2.H2 := by
  intro h1 h2 α P Q hval _ hsum
  by_cases h : ∀ i : Fin 4, ∀ j : ℕ, ¬ (3 ∣ ((729 : ℚ) * (α i).coeff j).den)
  · exact h1 α P Q hval h hsum
  · push Not at h
    exact h2 α P Q hval h hsum

end OMA.R_mo_446494_R2_H2_R1