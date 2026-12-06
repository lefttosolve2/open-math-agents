import Mathlib

/-! # Classification of quadratic submodules in ℂ[[t]]
https://mathoverflow.net/questions/283897

In orthonormal coordinates, a saturated submodule is specified by a frame with a left inverse (a basis of a direct summand). The complete invariant for such frames is the Gram matrix together with the special-orthogonal orbit of the residual frame, taken up to simultaneous reparametrization of the frame. -/
namespace OMA.S_mo_283897
abbrev R := PowerSeries ℂ
abbrev Mat (m n : ℕ) (K : Type) := Matrix (Fin m) (Fin n) K
noncomputable def red {m n : ℕ} (X : Mat m n R) : Mat m n ℂ := X.map PowerSeries.constantCoeff

def Special {K : Type} [CommRing K] {n : ℕ} (U : Mat n n K) : Prop := U.transpose * U = 1 ∧ U.det = 1

def cols {n k : ℕ} (X : Mat n k R) : Set (Fin n → R) := Set.range X.mulVec

theorem main : ∀ (n k : ℕ) (X Y : Mat n k R),
    (∃ L : Mat k n R, L * X = 1) → (∃ L : Mat k n R, L * Y = 1) →
    ((∃ U : Mat n n R, Special U ∧ cols (U * X) = cols Y) ↔
     ∃ C : Mat k k R, IsUnit C.det ∧
       X.transpose * X = (Y * C).transpose * (Y * C) ∧
       ∃ u : Mat n n ℂ, Special u ∧ u * red X = red (Y * C)) := by sorry
end OMA.S_mo_283897
