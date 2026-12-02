import Mathlib

/-!
# The edge-count conjecture for the four-point ray drawing

Source: https://oeis.org/A338423 (Lars Blomberg, 2020).
Drawing convention and illustrations: https://oeis.org/A338421.
Credit: @radiatus-generis

Place four points evenly spaced on a circle and draw `n` evenly spaced rays from each of
the points, with the first ray from each point pointing radially outward (opposite to the
direction to the center of the circle). Should a ray hit another of the four points, it
terminates there.

For the conjectured range `3 ≤ n ≤ 642`, edges include the surrounding bounding polygon
connecting the endpoints of the escaping rays on a circle enclosing all finite intersections:
each escaping ray supplies one unbounded radial edge and one side of the surrounding polygon.
Multiple collinear ray segments sharing the same endpoints are counted once as a single
undirected edge.

The quadratic table is asserted on its literal stated range `3 ≤ n ≤ 642`.
-/

namespace OMA.S_oeis_a338423

abbrev Point := ℝ × ℝ
abbrev Ray (n : ℕ) := Fin 4 × Fin n

noncomputable def unitVector (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

noncomputable def startPoint (i : Fin 4) : Point :=
  unitVector (Real.pi * (i.val : ℝ) / 2)

noncomputable def direction (n : ℕ) (r : Ray n) : Point :=
  unitVector (Real.pi * (r.1.val : ℝ) / 2 + 2 * Real.pi * (r.2.val : ℝ) / (n : ℝ))

noncomputable def rayPoint (n : ℕ) (r : Ray n) (t : ℝ) : Point :=
  startPoint r.1 + t • direction n r

def cross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

def onStoppedRay (n : ℕ) (r : Ray n) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ (i : Fin 4) (u : ℝ), i ≠ r.1 → 0 < u → u < t →
    rayPoint n r u ≠ startPoint i

def isFirstSourceHit (n : ℕ) (r : Ray n) (t : ℝ) : Prop :=
  onStoppedRay n r t ∧ ∃ i : Fin 4, i ≠ r.1 ∧ 0 < t ∧ rayPoint n r t = startPoint i

noncomputable def determinant (n : ℕ) (r s : Ray n) : ℝ :=
  cross (direction n r) (direction n s)

noncomputable def crossingParameter (n : ℕ) (r s : Ray n) : ℝ :=
  cross (startPoint s.1 - startPoint r.1) (direction n s) / determinant n r s

def isCrossing (n : ℕ) (r s : Ray n) : Prop :=
  determinant n r s ≠ 0 ∧
    onStoppedRay n r (crossingParameter n r s) ∧
    onStoppedRay n s (crossingParameter n s r)

/-- Endpoint tag along ray `r`: `none` is `t = 0`, `some s` with `s = r` is a first hit on
another source point, and `some s` with `s ≠ r` is a transverse crossing with ray `s`. -/
noncomputable def endpointParam (n : ℕ) (r : Ray n) (e : Option (Ray n)) : ℝ :=
  match e with
  | none => 0
  | some s =>
    if s = r then Classical.epsilon (fun t => isFirstSourceHit n r t)
    else crossingParameter n r s

def validEndpoint (n : ℕ) (r : Ray n) (e : Option (Ray n)) : Prop :=
  match e with
  | none => True
  | some s =>
    if s = r then ∃ t : ℝ, isFirstSourceHit n r t
    else isCrossing n r s

def isElementarySegment (n : ℕ) (r : Ray n) (e₁ e₂ : Option (Ray n)) : Prop :=
  validEndpoint n r e₁ ∧ validEndpoint n r e₂ ∧
    endpointParam n r e₁ < endpointParam n r e₂ ∧
    ∀ e : Option (Ray n), validEndpoint n r e →
      ¬ (endpointParam n r e₁ < endpointParam n r e ∧ endpointParam n r e < endpointParam n r e₂)

noncomputable def finiteSegments (n : ℕ) : Finset (Sym2 Point) := by
  classical
  exact ((Finset.univ : Finset (Ray n × Option (Ray n) × Option (Ray n))).filter fun p =>
    isElementarySegment n p.1 p.2.1 p.2.2).image fun p =>
      s(rayPoint n p.1 (endpointParam n p.1 p.2.1),
        rayPoint n p.1 (endpointParam n p.1 p.2.2))

def escapes (n : ℕ) (r : Ray n) : Prop :=
  ∀ (i : Fin 4) (t : ℝ), i ≠ r.1 → 0 < t → rayPoint n r t ≠ startPoint i

noncomputable def escapingRays (n : ℕ) : Finset (Ray n) := by
  classical
  exact Finset.univ.filter (escapes n)

noncomputable def a (n : ℕ) : ℕ :=
  (finiteSegments n).card + if 3 ≤ n then 2 * (escapingRays n).card else (escapingRays n).card

structure QuadraticRow where
  modulus : ℕ
  residues : List ℕ
  quadratic : ℤ
  linear : ℤ
  constant : ℤ
  denominator : ℤ

def quadraticRows : List QuadraticRow :=
  [⟨4, [2], 3, -5, 10, 1⟩,
   ⟨8, [1], 6, 13, -3, 2⟩,
   ⟨8, [3], 6, 13, -5, 2⟩,
   ⟨8, [4], 3, -9, 24, 1⟩,
   ⟨8, [5], 6, 13, 25, 2⟩,
   ⟨8, [7], 6, 13, -9, 2⟩,
   ⟨48, [0], 3, -35, -72, 1⟩,
   ⟨48, [8, 40], 3, -35, 160, 1⟩,
   ⟨48, [16, 32], 3, -35, 184, 1⟩,
   ⟨48, [24], 3, -35, 96, 1⟩]

def quadraticTableHolds (n : ℕ) : Prop :=
  ∀ row ∈ quadraticRows, n % row.modulus ∈ row.residues →
    row.denominator * (a n : ℤ) =
      row.quadratic * (n : ℤ) ^ 2 + row.linear * (n : ℤ) + row.constant

theorem main : ∀ n : ℕ, 3 ≤ n → n ≤ 642 → quadraticTableHolds n := by
  sorry

end OMA.S_oeis_a338423
