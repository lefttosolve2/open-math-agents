import Mathlib

/-!
# Exact sublevel sets on a Fourier-limited Cartesian grid

MathOverflow 56436, the discrete question.
https://mathoverflow.net/questions/56436

For a prescribed band of sampled Fourier modes, take the sine and cosine values
at each grid point. A subset is realizable exactly when the convex hulls of the
vectors for its points and for the remaining points are disjoint.
-/

open scoped BigOperators

namespace OMA.S_mo_56436

abbrev Grid (N : ℕ) := Fin N × Fin N

abbrev BandIndex {N : ℕ} (K : Finset (Grid N)) := {k // k ∈ K} × Bool

noncomputable def fourierValues {N : ℕ} (K : Finset (Grid N)) (x : Grid N) :
    BandIndex K → ℝ := fun ⟨⟨k, _⟩, sine⟩ =>
  let phase := 2 * Real.pi *
    ((k.1.val : ℝ) * x.1.val + (k.2.val : ℝ) * x.2.val) / (N : ℝ)
  if sine then Real.sin phase else Real.cos phase

theorem main : ∀ (N : ℕ) (_hN : 0 < N) (K : Finset (Grid N)) (S : Set (Grid N)),
    (∃ (a : BandIndex K → ℝ) (c : ℝ),
      ∀ x, x ∈ S ↔ (∑ i, a i * fourierValues K x i) ≤ c) ↔
    Disjoint (convexHull ℝ (fourierValues K '' S))
      (convexHull ℝ (fourierValues K '' Sᶜ)) := by
  sorry

end OMA.S_mo_56436
