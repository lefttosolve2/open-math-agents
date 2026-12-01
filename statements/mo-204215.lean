import Mathlib

/-!
# Antisymmetrization of the Hochschild cocycle

Source: https://mathoverflow.net/questions/204215
Credit: @zarnab222-dev

For a commutative unital complex algebra A and an (n+1)-argument cochain phi, the source defines the
Hochschild coboundary b phi and the antisymmetrization A_n phi (average over S_n of the signed
permutations of the last n arguments) and states: if b phi = 0 then also b(A_n phi) = 0.
This states the cases n = 2 and n = 3 of that claim, with b and A_n written out for these n
(A_2 has the factor 1/2! and two terms, A_3 the factor 1/3! and six terms).
Cochains take values in the complex numbers; multilinearity of phi is not assumed (the claim
holds for arbitrary functions, so the multilinear case is included).
-/

namespace OMA.S_mo_204215

/-- The Hochschild coboundary of a 3-argument cochain (case n = 2). -/
def hoch2 {A : Type} [CommRing A] (φ : A → A → A → ℂ) (a0 a1 a2 a3 : A) : ℂ :=
  φ (a0 * a1) a2 a3 - φ a0 (a1 * a2) a3 + φ a0 a1 (a2 * a3) - φ (a3 * a0) a1 a2

/-- The antisymmetrization A_2 of a 3-argument cochain. -/
noncomputable def anti2 {A : Type} [CommRing A] (φ : A → A → A → ℂ) (a0 a1 a2 : A) : ℂ :=
  (1 / 2) * (φ a0 a1 a2 - φ a0 a2 a1)

/-- The Hochschild coboundary of a 4-argument cochain (case n = 3). -/
def hoch3 {A : Type} [CommRing A] (φ : A → A → A → A → ℂ) (a0 a1 a2 a3 a4 : A) : ℂ :=
  φ (a0 * a1) a2 a3 a4 - φ a0 (a1 * a2) a3 a4 + φ a0 a1 (a2 * a3) a4 - φ a0 a1 a2 (a3 * a4)
    + φ (a4 * a0) a1 a2 a3

/-- The antisymmetrization A_3 of a 4-argument cochain. -/
noncomputable def anti3 {A : Type} [CommRing A] (φ : A → A → A → A → ℂ) (a0 a1 a2 a3 : A) : ℂ :=
  (1 / 6) * (φ a0 a1 a2 a3 - φ a0 a1 a3 a2 - φ a0 a2 a1 a3 + φ a0 a2 a3 a1 + φ a0 a3 a1 a2
    - φ a0 a3 a2 a1)

theorem main :
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : A → A → A → ℂ),
      (∀ a0 a1 a2 a3 : A, hoch2 φ a0 a1 a2 a3 = 0) →
      ∀ a0 a1 a2 a3 : A, hoch2 (anti2 φ) a0 a1 a2 a3 = 0) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : A → A → A → A → ℂ),
      (∀ a0 a1 a2 a3 a4 : A, hoch3 φ a0 a1 a2 a3 a4 = 0) →
      ∀ a0 a1 a2 a3 a4 : A, hoch3 (anti3 φ) a0 a1 a2 a3 a4 = 0) := by
  sorry

end OMA.S_mo_204215
