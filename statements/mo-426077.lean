import Mathlib

/-!
# ultrapower(ultrapower)=ultrapower

Source: https://mathoverflow.net/questions/426077 (posed by Anton Petrunin; tags mg.metric-geometry,
ultrafilters, ultrapowers).

Source statement: "Is there a nonprincipal ultrafilter $\omega$ on $\mathbb N$ such that for any metric
space $M$ there is an isometry $(M^\omega)^\omega\to M^\omega$? (In other words, the $\omega$-power of
$\omega$-power of $M$ is isometric to the $\omega$-power of $M$.)" The source adds that one may assume
$M$ has finite diameter, since otherwise $M^\omega$ is an $\infty$-metric space (distances may be
infinite), and the asker explains in a comment that the ω-power is the metric space obtained from the
space of sequences with the ω-limit pseudometric by identifying points at distance zero.

What is stated. `main` says: there is a nonprincipal ultrafilter `U` on `ℕ` such that for every metric
space `M` the ω-power of `M^U` is isometric to `M^U`, i.e. there is a distance-preserving bijection
`(M^U)^U → M^U`. A proof answers the source question yes; a refutation answers it no.

Conventions and reading.
* "Metric space" means `MetricSpace M` (finite distances), and `M` ranges over all metric spaces, as
  the source's question says; the finite-diameter remark only permits answerers to restrict, and for
  unbounded `M` the source itself takes `M^ω` to be an ∞-metric space. So the ω-powers carry distances
  in `ENNReal`.
* Nonprincipal: `U` contains no finite subset of `ℕ`.
* Isometry: a distance-preserving bijection, as the source's "In other words ... is isometric to"
  makes explicit (not merely a distance-preserving map into `M^ω`).
* The ω-powers are handled on sequences. `M^U` is `ℕ → M` with the pseudo-distance
  `powDist U M x y = lim_U d(x n, y n)`, and `(M^U)^U` is `ℕ → (ℕ → M)` with the pseudo-distance
  `ultraEdist U (powDist U M)`. (`ulim` is the actual ω-limit: `ENNReal` is compact Hausdorff and `U` is
  an ultrafilter.) Sequences of representatives give the same quotient as sequences of points of the
  quotient `M^U`, so the quotients of these two sequence spaces by distance zero are exactly
  `(M^U)^U` and `M^U`.
* A distance-preserving bijection between the quotients exists iff there is a map
  `f : (ℕ → (ℕ → M)) → (ℕ → M)` that preserves the pseudo-distances and is onto up to distance zero
  (every `z` is at distance `0` from some `f x`): such an `f` descends to the quotients (it keeps zero
  distances), the descended map is injective because it preserves distances and surjective by the second
  condition; conversely compose an isometry of the quotients with the quotient map and a section.
-/

universe u

namespace OMA.S_mo_426077

/-- The ω-limit of a family of extended distances along an ultrafilter `U` on `ℕ`.
The limit exists and is unique because `ENNReal` is compact Hausdorff and `U` is an ultrafilter. -/
noncomputable def ulim (U : Ultrafilter ℕ) (a : ℕ → ENNReal) : ENNReal :=
  Filter.limUnder (U : Filter ℕ) a

/-- The ω-power pseudo-distance on sequences `ℕ → X` for a distance `d` on `X`:
`ultraEdist U d x y = lim_U d (x n) (y n)`. -/
noncomputable def ultraEdist {X : Type*} (U : Ultrafilter ℕ) (d : X → X → ENNReal)
    (x y : ℕ → X) : ENNReal :=
  ulim U (fun n => d (x n) (y n))

/-- The distance of the ω-power `M^ω` of a metric space `M`, on sequences `ℕ → M`
(points at distance `0` represent the same point of `M^ω`). -/
noncomputable def powDist (U : Ultrafilter ℕ) (M : Type u) [MetricSpace M] :
    (ℕ → M) → (ℕ → M) → ENNReal :=
  ultraEdist U (fun a b : M => edist a b)

/-- There is a nonprincipal ultrafilter `U` on `ℕ` such that for every metric space `M` the ω-power
`(M^U)^U` is isometric to `M^U`: some map `f` from `ℕ → (ℕ → M)` (distance
`ultraEdist U (powDist U M)`) to `ℕ → M` (distance `powDist U M`) preserves distances and is onto up to
distance zero, i.e. it induces a distance-preserving bijection of the ω-powers. -/
theorem main : ∃ U : Ultrafilter ℕ, (∀ A : Set ℕ, A.Finite → A ∉ U) ∧
    ∀ (M : Type u) [MetricSpace M], ∃ f : (ℕ → (ℕ → M)) → (ℕ → M),
      (∀ x y : ℕ → (ℕ → M), powDist U M (f x) (f y) = ultraEdist U (powDist U M) x y) ∧
      ∀ z : ℕ → M, ∃ x : ℕ → (ℕ → M), powDist U M (f x) z = 0 := by
  sorry

end OMA.S_mo_426077
