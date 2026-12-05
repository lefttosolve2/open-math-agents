import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.MvPowerSeries.Rename

namespace OMA.S_mo_293431

open MvPowerSeries

-- The index n counts the variables after X₂, and none names X₁.
abbrev CoeffRing (K : Type) (n : ℕ) := MvPowerSeries (Fin (n + 1)) K
abbrev SeriesRing (K : Type) (n : ℕ) := MvPowerSeries (Option (Fin (n + 1))) K

def coeffVars (n : ℕ) : Fin (n + 1) ↪ Option (Fin (n + 1)) :=
  ⟨some, Option.some_injective _⟩

def keptCoeff (n : ℕ) : Fin 1 ↪ Fin (n + 1) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun j : Fin (n + 1) => j.val) h)⟩

def keptVars (n : ℕ) : Option (Fin 1) ↪ Option (Fin (n + 1)) :=
  ⟨Option.map (keptCoeff n), Option.map_injective (keptCoeff n).injective⟩

noncomputable def includeCoeffs (K : Type) [Field K] (n : ℕ) :
    CoeffRing K n →+* SeriesRing K n :=
  (rename (coeffVars n)).toRingHom

noncomputable def asSeries {K : Type} [Field K] {n : ℕ}
    (p : Polynomial (CoeffRing K n)) : SeriesRing K n :=
  p.eval₂ (includeCoeffs K n) (MvPowerSeries.X none)

def hasCoeffEmbedding {K : Type} [Field K] {n : ℕ}
    (p : Polynomial (CoeffRing K n)) : Prop :=
  Function.Injective
    ((Ideal.Quotient.mk (Ideal.span {asSeries p})).comp (includeCoeffs K n))

def IsMonomial {K : Type} [Field K] {n : ℕ} (J : Ideal (CoeffRing K n)) : Prop :=
  ∃ E : Set (Fin (n + 1) →₀ ℕ), J = Ideal.span ((fun d => monomial d (1 : K)) '' E)

def HasAtMost {R : Type} [CommRing R] (I : Ideal R) (C : ℕ) : Prop :=
  ∃ s : Finset R, Ideal.span (s : Set R) = I ∧ s.card ≤ C

def BoundsAt {K : Type} [Field K] (principal : Bool) (n : ℕ)
    (g : Polynomial (CoeffRing K 0)) (I₂ : Ideal (SeriesRing K 0)) (C : ℕ) : Prop :=
  ∀ (f : Polynomial (CoeffRing K n)) (I₁ : Ideal (SeriesRing K n)),
    f.Monic → Irreducible f → hasCoeffEmbedding f → asSeries f ∈ I₁ →
    f.map (killCompl (keptCoeff n)).toRingHom = g →
    I₁.map (killCompl (keptVars n)).toRingHom = I₂ →
    IsMonomial (I₁.comap (includeCoeffs K n)) →
    (principal = true → ∃ δ : CoeffRing K n,
      I₁.comap (includeCoeffs K n) = Ideal.span {δ}) →
    HasAtMost I₁ C

theorem main :
    ∀ (K : Type) [Field K] (g : Polynomial (CoeffRing K 0))
      (I₂ : Ideal (SeriesRing K 0)),
      g.Monic → Irreducible g → hasCoeffEmbedding g → asSeries g ∈ I₂ →
      (∃ γ : CoeffRing K 0, I₂.comap (includeCoeffs K 0) = Ideal.span {γ}) →
      (∃ C : ℕ, 0 < C ∧ BoundsAt true 1 g I₂ C) ∧
      (∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → BoundsAt false n g I₂ C) := by
  sorry

end OMA.S_mo_293431
