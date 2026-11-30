import Mathlib

open Set

namespace OMA.S_mo_165534

abbrev Point (n : ℕ) := Fin n → ℝ

def project {n : ℕ} (v : Point n) (S : Set (Point n)) : Set ℝ :=
  (fun x => v ⬝ᵥ x) '' S

def coordinate {n : ℕ} (i : Fin n) (S : Set (Point n)) : Set ℝ :=
  (fun x => x i) '' S

/-- After the coordinate projections of a finite point set are given, one
additional direction suffices. If the directions must be fixed in advance,
it suffices that they cannot be covered by N hyperplanes through the origin
when the unknown set has N points. The projections are sets of values. -/
theorem main :
    (∀ (n : ℕ) (S : Set (Point n)), S.Finite →
      ∃ v : Point n, ∀ T : Set (Point n),
        (∀ i, coordinate i S = coordinate i T) → project v S = project v T → S = T) ∧
    (∀ (n N : ℕ) (V : Set (Point n)),
      (∀ w : Fin N → Point n, (∀ i, w i ≠ 0) →
        ∃ v ∈ V, ∀ i, v ⬝ᵥ w i ≠ 0) →
      ∀ (S T : Finset (Point n)), S.card = N → T.card = N →
        (∀ v ∈ V, project v S = project v T) → S = T) := by
  sorry

end OMA.S_mo_165534
