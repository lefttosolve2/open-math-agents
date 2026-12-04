import Mathlib

/-!
# Nonuniqueness of Berry–Robbins solutions modulo the proposed gauge action

Source: https://mathoverflow.net/questions/441855

This answers both numbered conjectures in Edit 1. For every n ≥ 2 and every
principal SU(2) representation, each smooth Berry–Robbins solution has a
distinct gauge class represented by reversing the signs of all configuration
points. Both ordered configuration spaces in the source are included.

We identify ℝ³ with the traceless Hermitian two-by-two matrices and use
conjugation for the spin action. The flag manifold is represented by ordered
rank-one orthogonal projections from a unitary frame. The U(n) and SU(n)
quotients give the same flags because one can set the determinant of a
unitary frame to 1 by multiplying a column by a unit complex scalar.
Smoothness in projection coordinates is the usual flag-manifold smoothness.
On the centered configurations it is smoothness on their real linear
subspace. A principal SU(2) map into SU(n) is the irreducible representation
on ℂⁿ. The non-equivalence assertion allows even arbitrary pointwise
centralizer-valued functions, including the gauge maps of the source.
-/

namespace OMA.S_mo_441855

open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise

abbrev Point := ℝ × ℂ
abbrev Configuration (n : ℕ) := Fin n → Point
abbrev CMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℂ
abbrev U (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ
abbrev FlagCoordinates (n : ℕ) := Fin n → CMatrix n

def pointMatrix (p : Point) : CMatrix 2 :=
  !![(p.1 : ℂ), p.2; star p.2, -(p.1 : ℂ)]

noncomputable def spin (k : SU 2) (p : Point) : Point :=
  let A := (k : CMatrix 2) * pointMatrix p * star (k : CMatrix 2)
  ((A 0 0).re, A 0 1)

def configurations (n : ℕ) (centered : Bool) : Set (Configuration n) :=
  {x | Function.Injective x ∧ (centered = true → ∑ i, x i = 0)}

def coordinateProjection {n : ℕ} (i : Fin n) : CMatrix n :=
  Matrix.diagonal (Pi.single i 1)

def conjugate {n : ℕ} (a b : CMatrix n) : CMatrix n := a * b * star a

def IsFlag {n : ℕ} (p : FlagCoordinates n) : Prop :=
  ∃ u : U n, ∀ i, p i = conjugate (u : CMatrix n) (coordinateProjection i)

def Principal {n : ℕ} (rho : SU 2 →* SU n) : Prop :=
  ∀ E : Submodule ℂ (Fin n → ℂ),
    (∀ k : SU 2, ∀ v ∈ E, (rho k : CMatrix n).mulVec v ∈ E) → E = ⊥ ∨ E = ⊤

structure IsBerryRobbins {n : ℕ} (rho : SU 2 →* SU n) (centered : Bool)
    (f : Configuration n → FlagCoordinates n) : Prop where
  smooth : ContDiffOn ℝ ∞ f (configurations n centered)
  flags : ∀ x ∈ configurations n centered, IsFlag (f x)
  spin_equivariant : ∀ x ∈ configurations n centered, ∀ (k : SU 2) (i : Fin n),
    f (fun j => spin k (x j)) i = conjugate (rho k : CMatrix n) (f x i)
  perm_equivariant : ∀ x ∈ configurations n centered, ∀ (s : Equiv.Perm (Fin n)) (i : Fin n),
    f (x ∘ s) i = f x (s i)

def PointwiseGaugeEquivalent {n : ℕ} (rho : SU 2 →* SU n) (centered : Bool)
    (f g : Configuration n → FlagCoordinates n) : Prop :=
  ∃ h : Configuration n → U n,
    (∀ x ∈ configurations n centered, ∀ k : SU 2,
      Commute (h x : CMatrix n) (rho k : CMatrix n)) ∧
    ∀ x ∈ configurations n centered, ∀ i,
      g x i = conjugate (h x : CMatrix n) (f x i)

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (rho : SU 2 →* SU n), Principal rho →
    ∀ (centered : Bool) (f : Configuration n → FlagCoordinates n),
      IsBerryRobbins rho centered f →
        IsBerryRobbins rho centered (fun x => f (-x)) ∧
          ¬ PointwiseGaugeEquivalent rho centered f (fun x => f (-x)) := by
  sorry

end OMA.S_mo_441855
