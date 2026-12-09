import Mathlib

/-!
# Flat first-order deformations of maximal-minor Fitting ideals (MO 111729)

Source: https://mathoverflow.net/questions/111729

Let `(R, m)` be a complete Noetherian local ring over a field `k` of characteristic `0`,
and let `A` be a `p × q` matrix over `R` (`1 ≤ p ≤ q`) with ideal of maximal (`p × p`)
minors `I₀(A) = maxMinorsIdeal A`. For a perturbation matrix `B` over `R`, the first-order
deformation `A + ε B` over `DualNumber R = R[ε]/(ε²)` yields the quotient algebra
`DualNumber R ⧸ maxMinorsIdeal (deformMatrix A B)` over `DualNumber k`.

We state both parts of the resolution:
1. (Isolated curve singularity, possibly non-reduced at the closed point `m`):
   Whenever `I₀(A)` has expected codimension `q - p + 1`, `R ⧸ I₀(A)` has Krull dimension `1`,
   and `(R ⧸ I₀(A))_P` is a field for every prime `P ⊇ I₀(A)` with `P ≠ m` (i.e.
   `I₀(A) R_P = P R_P`, allowing non-reduced / embedded structure at `m`), there exists
   `N : ℕ` such that every perturbation `B` with entries in `m ^ N` gives a flat first-order
   deformation over `DualNumber k`.
2. (Sharpness without punctured-spectrum reducedness / Cohen-Macaulayness):
   Expected codimension alone does not suffice even for `I₀(A)` of a `1 × 2` matrix over a
   complete Noetherian local integral domain `(R, m)` over `ℚ` with `dim(R ⧸ I₀(A)) = 1`:
   for every `N : ℕ`, there exists `B` with entries in `m ^ N` whose first-order deformation
   is not flat over `DualNumber ℚ`.
-/

namespace OMA.S_mo_111729

/-- The canonical ring homomorphism `DualNumber k →+* DualNumber R` induced by `Algebra k R`. -/
def dualNumberRingHom (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    DualNumber k →+* DualNumber R :=
  (DualNumber.lift
    ⟨(Algebra.ofId k (DualNumber R), DualNumber.eps),
      DualNumber.eps_mul_eps, fun _ => DualNumber.commute_eps_left _⟩).toRingHom

/-- The ideal of maximal (`p × p`) minors of a `p × q` matrix `A` over `R`. -/
def maxMinorsIdeal {R : Type*} [CommRing R] {p q : ℕ} (A : Matrix (Fin p) (Fin q) R) :
    Ideal R :=
  Ideal.span (Set.range (fun c : Fin p → Fin q => (A.submatrix id c).det))

/-- First-order matrix deformation `A + ε B` over `DualNumber R`. -/
def deformMatrix {R : Type*} [CommRing R] {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) R) : Matrix (Fin p) (Fin q) (DualNumber R) :=
  Matrix.of fun i j => TrivSqZeroExt.inl (A i j) + TrivSqZeroExt.inr (B i j)

/-- Flatness of the first-order deformation `DualNumber R ⧸ I₀(A + ε B)` over `DualNumber k`. -/
def IsFlatFirstOrderDeformation {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {p q : ℕ} (A B : Matrix (Fin p) (Fin q) R) : Prop :=
  letI : Algebra (DualNumber k) (DualNumber R) := (dualNumberRingHom k R).toAlgebra
  Module.Flat (DualNumber k) (DualNumber R ⧸ maxMinorsIdeal (deformMatrix A B))

/-- `R ⧸ I` is a 1-dimensional local ring whose localization at every non-maximal prime
containing `I` is a field (an isolated curve singularity, possibly non-reduced at `m`). -/
def IsIsolatedCurveSingularity {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ringKrullDim (R ⧸ I) = 1 ∧
    ∀ (P : Ideal R) [P.IsPrime], I ≤ P → P ≠ IsLocalRing.maximalIdeal R →
      I.map (algebraMap R (Localization.AtPrime P)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime P)

/-- Every entry of `B` lies in the `N`-th power of the maximal ideal of `R`. -/
def HasEntriesInPowMax {R : Type*} [CommRing R] [IsLocalRing R] {p q : ℕ}
    (N : ℕ) (B : Matrix (Fin p) (Fin q) R) : Prop :=
  ∀ i j, B i j ∈ IsLocalRing.maximalIdeal R ^ N

theorem main :
    (∀ (k R : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
        [IsLocalRing R] [IsNoetherianRing R]
        [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
        (p q : ℕ), 1 ≤ p → p ≤ q →
        ∀ (A : Matrix (Fin p) (Fin q) R),
          (maxMinorsIdeal A).height = ((q - p + 1 : ℕ) : ℕ∞) →
          IsIsolatedCurveSingularity (maxMinorsIdeal A) →
          ∃ N : ℕ, ∀ B : Matrix (Fin p) (Fin q) R,
            HasEntriesInPowMax N B → IsFlatFirstOrderDeformation (k := k) A B) ∧
    (∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℚ R)
        (_ : IsLocalRing R) (_ : IsNoetherianRing R)
        (_ : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
        (A : Matrix (Fin 1) (Fin 2) R),
          (maxMinorsIdeal A).height = 2 ∧
          ringKrullDim (R ⧸ maxMinorsIdeal A) = 1 ∧
          ∀ N : ℕ, ∃ B : Matrix (Fin 1) (Fin 2) R,
            HasEntriesInPowMax N B ∧ ¬ IsFlatFirstOrderDeformation (k := ℚ) A B) := by
  sorry

end OMA.S_mo_111729
