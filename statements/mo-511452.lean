import Mathlib

/-!
# Sublevel sets of Cantor percolation

Source: https://mathoverflow.net/questions/511452
Credit: @bufoproover

For a real number `0 < α < 1/3`, start at stage `0` with the closed interval
`[-1/2, 1/2]`. At each stage `k = 1, 2, ...`, remove the open middle
interval of length `α^k` from each surviving closed interval. Intersect the
unions of surviving intervals over all stages, and let `C` be the union of
all integer translates of that intersection.

Let `T = ℝⁿ \ Cⁿ`, where `Cⁿ` consists of the points all of whose coordinates
lie in `C`. For points in `T`, the intrinsic distance `d_T` is the infimum of
the Euclidean lengths of continuous rectifiable paths in `T` joining the
points. Paths are parametrized on `[0, 1]`, and their length is their total
variation in the ambient Euclidean metric. Take `n ≥ 2`, since in dimension
one the intrinsic distance need not be finite. Let `u` be the unique
ambient-Lipschitz extension from the dense set `T` of `d_T(·, 0)`, given at
each point by taking the limit from within `T`.

The question asks for the asymptotic behavior of `Vol({x | u(x) ≤ t}) /
Vol(B_t)` as real `t` tends to positive infinity. Here `Vol` is Lebesgue
volume and `B_t` is the closed Euclidean ball of radius `t` centered at the
origin. The source remarks that the sublevel set lies between the closed
ℓ₁ ball and the closed Euclidean ball of radius `t`, so the ratio is bounded
below by a positive constant and above by `1`.

The limit formulation is that the ratio tends to `Vol(K) / Vol(B_1)`,
where `K` is the closed convex hull of the vectors `z / d_T(0, z)` for
all nonzero integer lattice vectors `z`. The limit is thus specified by
intrinsic lattice distances rather than by a closed-form expression in
`α` and `n`.
-/

namespace OMA.S_mo_511452

open Set Filter MeasureTheory
open scoped ENNReal Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def survivingIntervals (α : ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => {(-(1 / 2), 1 / 2)}
  | k + 1 =>
      ((fun p : ℝ × ℝ => (p.1, (p.1 + p.2 - α ^ (k + 1)) / 2)) ''
        survivingIntervals α k) ∪
      ((fun p : ℝ × ℝ => ((p.1 + p.2 + α ^ (k + 1)) / 2, p.2)) ''
        survivingIntervals α k)

noncomputable def periodicCantor (α : ℝ) : Set ℝ :=
  ⋃ j : ℤ, (fun x : ℝ => x + (j : ℝ)) ''
    (⋂ k : ℕ, ⋃ p ∈ survivingIntervals α k, Icc p.1 p.2)

def tubes (α : ℝ) (n : ℕ) : Set (E n) :=
  {x : E n | ∀ i : Fin n, x.ofLp i ∈ periodicCantor α}ᶜ

noncomputable def intrinsicEDist {n : ℕ} (T : Set (E n)) (x y : E n) : ℝ≥0∞ :=
  sInf {l : ℝ≥0∞ | l < ⊤ ∧
    ∃ γ : Path x y, Set.range (fun s : ↑unitInterval => γ s) ⊆ T ∧
      eVariationOn (fun s : ↑unitInterval => γ s) Set.univ = l}

noncomputable def arrivalTime (α : ℝ) (n : ℕ) (x : E n) : ℝ :=
  Filter.limUnder (nhdsWithin x (tubes α n))
    (fun y => (intrinsicEDist (tubes α n) y 0).toReal)

noncomputable def latticePoint {n : ℕ} (z : Fin n → ℤ) : E n :=
  WithLp.toLp 2 (fun i : Fin n => (z i : ℝ))

noncomputable def limitBody (α : ℝ) (n : ℕ) : Set (E n) :=
  closure (convexHull ℝ {x : E n | ∃ z : Fin n → ℤ, z ≠ 0 ∧
    x = (intrinsicEDist (tubes α n) 0 (latticePoint z)).toReal⁻¹ • latticePoint z})

theorem main :
    ∀ (α : ℝ), 0 < α → α < 1 / 3 → ∀ n : ℕ, 2 ≤ n →
      Tendsto
        (fun t : ℝ =>
          volume.real {x : E n | arrivalTime α n x ≤ t} /
            volume.real (Metric.closedBall (0 : E n) t))
        atTop
        (𝓝 (volume.real (limitBody α n) /
          volume.real (Metric.closedBall (0 : E n) 1))) := by
  sorry

end OMA.S_mo_511452
