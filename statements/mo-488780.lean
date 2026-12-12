import Mathlib

/-!
# Distance function associated with a positive semidefinite metric

Source: https://mathoverflow.net/questions/488780

Given the positive semidefinite metric on `ℝ² ≃ ℂ`
`ds² = |z² - 1|² |dz|² = (x⁴ + y⁴ + 2 x² y² - 2 x² + 2 y² + 1)(dx² + dy²)`,
which vanishes precisely at `z = ±1` and is positive definite elsewhere, its geodesics away from
`±1` are preimages of straight lines under the cubic branched cover `f(z) = z³ / 3 - z`.

The preimage `f⁻¹(ℝ)` consists of the real axis `y = 0` and the hyperbola `x² - y² / 3 = 1`, which
decompose `ℂ` into six closed half-plane regions `P₀, ..., P₅` on each of which `f` is a
homeomorphism onto the closed upper or lower half-plane. We give an explicit closed-form formula
`explicitDist p₁ p₂` for the intrinsic curve-length infimum `intrinsicDist p₁ p₂`, prove that
`intrinsicDist p₁ p₂ = explicitDist p₁ p₂` defines a genuine metric on `ℂ`, and prove that for
every pair `p₁, p₂ ∈ ℂ` the infimum is achieved by a `C¹` piecewise-geodesic curve.
-/

namespace OMA.S_mo_488780

/-- The cubic branched cover `f(z) = z³ / 3 - z` whose derivative is `z² - 1`. -/
noncomputable def cubicMap (z : ℂ) : ℂ :=
  z ^ 3 / 3 - z

/-- The positive semidefinite metric weight
`g(x + iy) = x⁴ + y⁴ + 2x²y² - 2x² + 2y² + 1 = |z² - 1|²`. -/
def metricWeight (z : ℂ) : ℝ :=
  z.re ^ 4 + z.im ^ 4 + 2 * z.re ^ 2 * z.im ^ 2 - 2 * z.re ^ 2 + 2 * z.im ^ 2 + 1

/-- The length of a `C¹` curve `γ : ℝ → ℂ` on `[0, 1]` with respect to `ds² = g(z) |dz|²`. -/
noncomputable def curveLength (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (metricWeight (γ t)) * ‖deriv γ t‖

/-- The intrinsic distance `d(p₁, p₂)` defined as the infimum of lengths of `C¹` curves
connecting `p₁` to `p₂`. -/
noncomputable def intrinsicDist (p₁ p₂ : ℂ) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ 0 = p₁ ∧ γ 1 = p₂ ∧ curveLength γ = L}

/-- A curve `γ` is a geodesic segment on `[a, b]` if `cubicMap ∘ γ` moves monotonically along a
Euclidean line segment in `ℂ` (the preimage of a line under `f(z) = z³ / 3 - z`). -/
def IsGeodesicSegment (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∃ (w₀ w₁ : ℂ) (s : ℝ → ℝ),
    MonotoneOn s (Set.Icc a b) ∧ s a = 0 ∧ s b = 1 ∧
      ∀ t ∈ Set.Icc a b, cubicMap (γ t) = ((1 - s t : ℝ) : ℂ) * w₀ + ((s t : ℝ) : ℂ) * w₁

/-- A curve `γ : ℝ → ℂ` is piecewise geodesic on `[0, 1]` if `[0, 1]` partitions into finitely
many subintervals on each of which `γ` is a geodesic segment. -/
def IsPiecewiseGeodesic (γ : ℝ → ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
    Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ∀ i : Fin m, IsGeodesicSegment γ (t i.castSucc) (t i.succ)

/-- Real-axis crossing parameter of the Euclidean segment `[w₁, w₂]` when `w₁.im ≠ w₂.im`. -/
noncomputable def realCrossing (w₁ w₂ : ℂ) : ℝ :=
  (w₂.im * w₁.re - w₁.im * w₂.re) / (w₂.im - w₁.im)

/-- Shortest Euclidean length from `w₁` to `w₂` passing through the ray `(-∞, b] ⊆ ℝ`. -/
noncomputable def minSegLe (b : ℝ) (w₁ w₂ : ℂ) : ℝ :=
  if w₁.im = w₂.im then
    if min w₁.re w₂.re ≤ b then ‖w₁ - w₂‖ else ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖
  else
    if realCrossing w₁ w₂ ≤ b then ‖w₁ - w₂‖ else ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖

/-- Shortest Euclidean length from `w₁` to `w₂` passing through the ray `[a, +∞) ⊆ ℝ`. -/
noncomputable def minSegGe (a : ℝ) (w₁ w₂ : ℂ) : ℝ :=
  if w₁.im = w₂.im then
    if a ≤ max w₁.re w₂.re then ‖w₁ - w₂‖ else ‖w₁ - (a : ℂ)‖ + ‖w₂ - (a : ℂ)‖
  else
    if a ≤ realCrossing w₁ w₂ then ‖w₁ - w₂‖ else ‖w₁ - (a : ℂ)‖ + ‖w₂ - (a : ℂ)‖

/-- Shortest Euclidean length from `w₁` to `w₂` passing through the closed interval `[a, b] ⊆ ℝ`. -/
noncomputable def minSegIcc (a b : ℝ) (w₁ w₂ : ℂ) : ℝ :=
  if w₁.im = w₂.im then
    if max w₁.re w₂.re < a then ‖w₁ - (a : ℂ)‖ + ‖w₂ - (a : ℂ)‖
    else if b < min w₁.re w₂.re then ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖
    else ‖w₁ - w₂‖
  else
    if realCrossing w₁ w₂ < a then ‖w₁ - (a : ℂ)‖ + ‖w₂ - (a : ℂ)‖
    else if b < realCrossing w₁ w₂ then ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖
    else ‖w₁ - w₂‖

/-- Canonical index in `Fin 6` of the half-plane region `P₀, ..., P₅` containing `z`:
- `0, 1`: left sheet `x ≤ 0, x² - y²/3 ≥ 1` with `y ≥ 0` (`0`) or `y ≤ 0` (`1`);
- `2, 3`: middle sheet `x² - y²/3 ≤ 1` with `y ≥ 0` (`2`) or `y ≤ 0` (`3`);
- `4, 5`: right sheet `x ≥ 0, x² - y²/3 ≥ 1` with `y ≥ 0` (`4`) or `y ≤ 0` (`5`). -/
noncomputable def pieceIdx (z : ℂ) : Fin 6 :=
  if z.re ^ 2 - z.im ^ 2 / 3 < 1 then
    if 0 ≤ z.im then 2 else 3
  else if z.re ≤ 0 then
    if 0 ≤ z.im then 0 else 1
  else
    if 0 ≤ z.im then 4 else 5

/-- Explicit distance formula on pairs of half-plane indices `(i, j)` and images `(w₁, w₂)`. -/
noncomputable def distPiece (i : Fin 6) (w₁ : ℂ) (j : Fin 6) (w₂ : ℂ) : ℝ :=
  if i = j then ‖w₁ - w₂‖
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then minSegLe (2 / 3) w₁ w₂
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then minSegGe (2 / 3) w₁ w₂
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then minSegGe (2 / 3) w₁ w₂
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then minSegIcc (-(2 / 3)) (2 / 3) w₁ w₂
  else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then minSegLe (-(2 / 3)) w₁ w₂
  else if (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) then minSegLe (-(2 / 3)) w₁ w₂
  else if (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) then minSegGe (-(2 / 3)) w₁ w₂
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
    ‖w₁ - ((2 / 3 : ℝ) : ℂ)‖ + ‖w₂ - ((2 / 3 : ℝ) : ℂ)‖
  else if (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then
    ‖w₁ + ((2 / 3 : ℝ) : ℂ)‖ + ‖w₂ + ((2 / 3 : ℝ) : ℂ)‖
  else if (i = 0 ∨ i = 1) ∧ (j = 4 ∨ j = 5) then
    ‖w₁ - ((2 / 3 : ℝ) : ℂ)‖ + 4 / 3 + ‖w₂ + ((2 / 3 : ℝ) : ℂ)‖
  else
    ‖w₁ + ((2 / 3 : ℝ) : ℂ)‖ + 4 / 3 + ‖w₂ - ((2 / 3 : ℝ) : ℂ)‖

/-- Explicit closed-form distance function for `ds² = |z² - 1|² |dz|²`. -/
noncomputable def explicitDist (p₁ p₂ : ℂ) : ℝ :=
  distPiece (pieceIdx p₁) (cubicMap p₁) (pieceIdx p₂) (cubicMap p₂)

/-- Complete solution to MathOverflow 488780 for `ds² = |z² - 1|² |dz|²`:
1. The metric weight equals `|z² - 1|²`, is nonnegative, and vanishes precisely at `z = ±1`.
2. The intrinsic curve-length infimum equals the explicit closed-form distance `explicitDist`.
3. `intrinsicDist` is a genuine metric on `ℂ` (positive definite, symmetric, triangle inequality).
4. For every pair `p₁, p₂ ∈ ℂ`, there is a `C¹` piecewise-geodesic curve from `p₁` to `p₂`
   whose length attains `intrinsicDist p₁ p₂`. -/
theorem main :
    (∀ z : ℂ, metricWeight z = ‖z ^ 2 - 1‖ ^ 2 ∧
      (metricWeight z = 0 ↔ z = 1 ∨ z = -1) ∧ 0 ≤ metricWeight z) ∧
    (∀ p₁ p₂ : ℂ, intrinsicDist p₁ p₂ = explicitDist p₁ p₂) ∧
    ((∀ p₁ p₂ : ℂ, intrinsicDist p₁ p₂ = 0 ↔ p₁ = p₂) ∧
      (∀ p₁ p₂ : ℂ, intrinsicDist p₁ p₂ = intrinsicDist p₂ p₁) ∧
      (∀ p₁ p₂ p₃ : ℂ, intrinsicDist p₁ p₃ ≤ intrinsicDist p₁ p₂ + intrinsicDist p₂ p₃)) ∧
    (∀ p₁ p₂ : ℂ, ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ 0 = p₁ ∧ γ 1 = p₂ ∧
      IsPiecewiseGeodesic γ ∧ curveLength γ = intrinsicDist p₁ p₂) := by
  sorry

end OMA.S_mo_488780
