import Mathlib

/-!
# Connected components of a certain real homogeneous space

Source: https://mathoverflow.net/questions/213000
Credit: @SirMacke

Let `m > 0`, `G = SU(2m,4m)`, `H = SU(2m,2m) × SU(2m)` embedded block-diagonally in `G`,
and `X = G/H` (an affine real variety). The source states that `X(ℝ)` has exactly `m + 1`
connected components (for the Euclidean topology), and asks for a proof of this without
Galois cohomology. The mathematical claim, `#π₀(X(ℝ)) = m + 1`, is stated below.

Conventions (standard, made explicit here):
* `G` is the real form of `SL(6m, ℂ)` given by the real structure
  `σ(g) = J (gᴴ)⁻¹ J`, where `J = diag(I_{2m}, -I_{2m}, -I_{2m})` is the hermitian form of
  signature `(2m, 4m)`; so `G(ℝ) = {g ∈ SL(6m,ℂ) | gᴴ J g = J} = SU(2m,4m)`.
* `H(ℂ) = SL(4m, ℂ) × SL(2m, ℂ)`, block diagonal (first `4m` coordinates, last `2m`
  coordinates). It is `σ`-stable, and its real points are `SU(2m,2m) × SU(2m)` (the form `J`
  restricts to signature `(2m,2m)` on the first block and is negative definite on the second).
* `X(ℂ) = G(ℂ)/H(ℂ)` with the quotient topology, which is the analytic topology of the
  complex variety `G/H`; `σ` descends to `X(ℂ)` and `X(ℝ)` is its fixed-point set, with the
  subspace topology.
-/

namespace OMA.S_mo_213000

open Matrix

/-- The complex `6m × 6m` matrices. -/
abbrev Mat (m : ℕ) := Matrix (Fin (6 * m)) (Fin (6 * m)) ℂ

/-- `G(ℂ) = SL(6m, ℂ)`, with the subspace topology. -/
abbrev SLC (m : ℕ) := {g : Mat m // g.det = 1}

/-- The hermitian form `J = diag(I_{2m}, -I_{4m})` of signature `(2m, 4m)`. -/
def J (m : ℕ) : Mat m :=
  Matrix.diagonal fun i => if i.val < 2 * m then (1 : ℂ) else -1

/-- `IsSigma m g g'` says `g' = σ(g) = J (gᴴ)⁻¹ J`, the real structure on `SL(6m, ℂ)` whose
real points are `SU(2m, 4m)`. Since `J² = 1`, `g' = J (gᴴ)⁻¹ J` is equivalent to
`gᴴ J g' J = 1`, which is the form used (it avoids matrix inversion). -/
def IsSigma (m : ℕ) (g g' : Mat m) : Prop := gᴴ * J m * g' * J m = 1

/-- `H(ℂ) = SL(4m, ℂ) × SL(2m, ℂ)`, embedded block-diagonally (blocks: first `4m`
coordinates and last `2m` coordinates). The determinant of the second block is then
automatically `1` for an element of `SL(6m, ℂ)`. -/
def InH (m : ℕ) (h : Mat m) : Prop :=
  (∀ i j : Fin (6 * m), (i.val < 4 * m ↔ j.val < 4 * m) ∨ h i j = 0) ∧
  (Matrix.of fun i j : Fin (4 * m) =>
      h (Fin.castLE (by omega) i) (Fin.castLE (by omega) j)).det = 1

/-- `g ~ g'` iff `g' = g h` for some `h ∈ H(ℂ)`, i.e. `g H(ℂ) = g' H(ℂ)`. -/
def Rel (m : ℕ) (g g' : SLC m) : Prop := ∃ h : Mat m, InH m h ∧ g'.val = g.val * h

/-- `X(ℂ) = G(ℂ)/H(ℂ)`, with the quotient topology. -/
abbrev XC (m : ℕ) := Quot (Rel m)

/-- `X(ℝ)`: the points of `X(ℂ)` fixed by the real structure induced by `σ`. -/
def XR (m : ℕ) : Set (XC m) :=
  {x | ∃ g g' : SLC m, Quot.mk _ g = x ∧ IsSigma m g.val g'.val ∧ Quot.mk _ g' = x}

/-- For every `m > 0`, `X(ℝ) = (SU(2m,4m)/(SU(2m,2m) × SU(2m)))(ℝ)` has exactly `m + 1`
connected components. -/
theorem main : ∀ m : ℕ, 0 < m → Nat.card (ConnectedComponents (XR m)) = m + 1 := by
  sorry

end OMA.S_mo_213000
