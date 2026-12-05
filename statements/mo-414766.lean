import Mathlib

namespace OMA.S_mo_414766

open scoped BigOperators

/-- A finite test using only powers, elements, and finite linear combinations. -/
def RadicalCombination {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (x : R) : Prop :=
  ∃ (m : ℕ) (c : Fin n → R), ∑ i, c i * a i = x ^ m

def ReflectsCombinations {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A) (x : A), RadicalCombination (f ∘ a) (f x) → RadicalCombination a x

def GeneratesBasicOpens {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∀ b : B, ∃ (n : ℕ) (a : Fin n → A),
    RadicalCombination (f ∘ a) b ∧ ∀ i, RadicalCombination (fun _ : Fin 1 => b) (f (a i))

/-- Ring-element criteria for surjectivity on spectra and for a homeomorphism on spectra. -/
theorem main :
    ∀ (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B),
      (Function.Surjective (PrimeSpectrum.comap f) ↔ ReflectsCombinations f) ∧
      ((∃ e : PrimeSpectrum B ≃ₜ PrimeSpectrum A, ∀ p, e p = PrimeSpectrum.comap f p) ↔
        ReflectsCombinations f ∧ GeneratesBasicOpens f) := by
  sorry

end OMA.S_mo_414766
