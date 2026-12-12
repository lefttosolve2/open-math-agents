import Mathlib

/-!
# A contraction test using affine charts in the function field
Source: https://mathoverflow.net/questions/250993
Credit: @asternberg

A separated target need not be projective. Choose finite-type domains
Rᵢ in the common function field. The proposed chart intersections
are Spec(Rᵢ Rⱼ), required to project by open immersions. A chart
is available at a point of a second chart exactly when its generators
are regular there. The following denominator calculation proves the
essential cocycle condition, so the test only needs pairwise overlaps.
The PR gives the image test and the simpler projective criterion.
-/
namespace OMA.S_mo_250993
def seen {K : Type} [Field K] (R : Subring K) (m : Set K) (x : K) : Prop :=
  ∃ a ∈ R, ∃ b ∈ R, b ∉ m ∧ b*x = a
theorem main : ∀ (K : Type) [Field K] (R S : Subring K) (m n : Set K),
    (∀ b ∈ R, ∀ d ∈ R, b ∉ m → d ∉ m → b*d ∉ m) →
    (∀ x ∈ S, seen R m x) →
    (∀ b ∈ R, ∀ a ∈ R, ∀ x ∈ S, b ∉ m → b*x=a → x ∉ n → a ∉ m) →
    ∀ z, seen S n z → seen R m z := by
  sorry
end OMA.S_mo_250993
