import Mathlib

/-!
# Diffeomorphisms preserving "nice" smooth functions

Source: https://mathoverflow.net/questions/292136
Credit: @SirMacke

Question (MathOverflow 292136): let `D` be the open unit disc in `ℝ²` and `U` the interior of
Koch's snowflake (Falconer, *Fractal Geometry*, figure 0.2). For an open set `V ⊆ ℝ²` let
`𝒮(V) = {f ∈ C^∞(V) | ∃ F ∈ C^∞(ℝ²), F|_V = f and the Taylor series T_z F ≡ 0 for all z ∉ V}`.
"Does there exist a diffeomorphism `ν : D → U` such that `ν^*(𝒮(U)) ⊆ 𝒮(D)` and
`(ν⁻¹)^*(𝒮(D)) ⊆ 𝒮(U)`, where `ν^*(f) := f ∘ ν`?" (The asker suspects a negative answer.)

Formalization notes:
* `ℝ²` is modelled by `ℂ` with its real structure; smoothness is `ContDiff ℝ ∞` / `ContDiffOn ℝ ∞`
  (`C^∞`, not analytic). `D = Metric.ball 0 1`.
* The Koch curve on the segment `[0,1]` is the attractor of the four similarities
  `z/3`, `1/3 + ω z/3`, `1/3 + ω/3 + ω̄ z/3`, `2/3 + z/3` with `ω = exp(iπ/3)` (called `w6` in Lean, since `ω` is notation in `ContDiff`) (the middle third
  replaced by the two upper sides of an equilateral triangle). Since `0` is a point of the attractor
  (fixed point of `z ↦ z/3`), the attractor equals the closure of the orbit of `0` under all finite
  compositions of these maps; that closure is used as the definition (`kochCurve`).
* The snowflake curve is the union of three copies of the Koch curve placed on the sides of the
  equilateral triangle `0 → ω → 1 → 0`. This triangle is traversed clockwise, so the copy on a side
  `a → b`, i.e. `{a + (b - a) z | z ∈ kochCurve}`, bulges to the left of `a → b`, which is outward:
  this is the usual snowflake. Its interior `U` is the (bounded) connected component of the
  complement of the curve containing the centre `(1 + ω)/3` of the triangle.
  Falconer's snowflake differs from this one by a similarity of the plane; the question is invariant
  under similarities (they preserve `C^∞` and flat functions), so the size and position do not matter.
* `𝒮(V)` is represented as a set of functions `ℂ → ℝ` (only the values on `V` matter): `f ∈ 𝒮(V)`
  iff some `F` with `ContDiff ℝ ∞ F` agrees with `f` on `V` and all iterated derivatives of `F`
  (including the 0-th, i.e. `F` itself) vanish at every point outside `V`; this is "`T_z F ≡ 0`".
  Smoothness of `f` on `V` follows from `F`.
* A diffeomorphism `ν : D → U` is given by maps `ν μ : ℂ → ℂ`, smooth on `D` resp. `U`, mapping
  `D` into `U` resp. `U` into `D`, inverse to each other there. `ν^*(𝒮(U)) ⊆ 𝒮(D)` becomes
  `∀ f ∈ 𝒮(U), f ∘ ν ∈ 𝒮(D)` (only the values of `f ∘ ν` on `D` matter), and similarly with `μ = ν⁻¹`.
* `main` states the affirmative alternative (such a `ν` exists); the question is answered by a
  proof of `main` or of its negation.
-/

open scoped ContDiff

namespace OMA.S_mo_292136

/-- `w6 = exp(iπ/3)`, a primitive sixth root of unity. -/
noncomputable def w6 : ℂ := Complex.exp (Real.pi / 3 * Complex.I)

/-- The four similarities of the Koch curve on `[0, 1]`. -/
noncomputable def kochMap : Fin 4 → ℂ → ℂ
  | 0 => fun z => z / 3
  | 1 => fun z => 1 / 3 + w6 * z / 3
  | 2 => fun z => 1 / 3 + w6 / 3 + (starRingEnd ℂ w6) * z / 3
  | 3 => fun z => 2 / 3 + z / 3

/-- The Koch curve joining `0` to `1`: the closure of the orbit of `0` under finite compositions
of the maps `kochMap i` (equivalently, the attractor of this iterated function system). -/
noncomputable def kochCurve : Set ℂ :=
  closure {z | ∃ l : List (Fin 4), z = l.foldr (fun i w => kochMap i w) 0}

/-- The Koch snowflake curve: copies of the Koch curve on the three sides of the clockwise
equilateral triangle `0 → w6 → 1 → 0`, bulging outward. -/
noncomputable def snowflakeCurve : Set ℂ :=
  (fun z => w6 * z) '' kochCurve ∪ (fun z => w6 + (1 - w6) * z) '' kochCurve ∪
    (fun z => 1 - z) '' kochCurve

/-- `U`: the interior of Koch's snowflake, the component of the complement of the snowflake curve
containing the centre of the triangle. -/
noncomputable def U : Set ℂ := connectedComponentIn snowflakeCurveᶜ ((1 + w6) / 3)

/-- `D`: the open unit disc. -/
def D : Set ℂ := Metric.ball 0 1

/-- `𝒮(V)`: functions on `V` that extend to a smooth function on the plane whose Taylor series
vanishes identically at every point outside `V`. -/
def S (V : Set ℂ) : Set (ℂ → ℝ) :=
  {f | ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧ Set.EqOn F f V ∧
    ∀ z ∉ V, ∀ n : ℕ, iteratedFDeriv ℝ n F z = 0}

/-- MathOverflow 292136, affirmative alternative: there is a diffeomorphism `ν : D → U` with
`ν^*(𝒮(U)) ⊆ 𝒮(D)` and `(ν⁻¹)^*(𝒮(D)) ⊆ 𝒮(U)`. -/
theorem main : ∃ ν μ : ℂ → ℂ,
    Set.MapsTo ν D U ∧ Set.MapsTo μ U D ∧ Set.InvOn μ ν D U ∧
    ContDiffOn ℝ ∞ ν D ∧ ContDiffOn ℝ ∞ μ U ∧
    (∀ f ∈ S U, f ∘ ν ∈ S D) ∧ (∀ g ∈ S D, g ∘ μ ∈ S U) := by
  sorry

end OMA.S_mo_292136
