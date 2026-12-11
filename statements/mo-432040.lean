import Mathlib

/-!
# Generic set-theoretic intersection of high-codimension projective subvarieties

Source: https://mathoverflow.net/questions/432040

MathOverflow 432040 asks whether, for a complex projective variety `X`, a fixed subvariety `Y`
of `X`, and fixed `r, d` much smaller than `codim_X(Y)`, the effective irreducible algebraic
`r`-cycles of degree `d` on `X` set-theoretically disjoint from `Y` form a dense subset of the
Chow variety `C_{r, d}(X) \ C_{r, d}(Y)`.

For `r = 1` and `d = 1`, every effective algebraic `1`-cycle of degree `1` in `ℙ^m(ℂ)` is an
irreducible projective line, so the Chow variety `C_{1, 1}(X)` is canonically the Fano variety
of lines `F_1(X) ⊆ Gr(2, m + 1)` equipped with its projective Zariski topology via the Plücker
embedding into `ℙ(⋀^2 ℂ^{m+1})`.

We formalize the affirmative claim in the restricted special case `r = 1`, `d = 1`, with
`X = V(F) ⊆ ℙ^{N+1}(ℂ)` a smooth irreducible projective hypersurface of arbitrarily large
dimension `N ≥ C₀` (allowing any threshold `C₀` to capture `r, d ≪ codim_X(Y)`), and `Y = {p}`
a closed point of `X` (so `codim_X(Y) = N ≥ C₀` and `C_{1, 1}(Y) = ∅`), additionally assuming
that the disjoint locus is nonempty. Refuting this restricted affirmative statement therefore
unconditionally refutes the general question (in both the Zariski and analytic topologies).
-/

namespace OMA.S_mo_432040

/-- A closed point of complex projective space `ℙ^m(ℂ)`, modeled as a `1`-dimensional subspace
of `ℂ^{m+1}`. -/
abbrev ProjPoint (m : ℕ) :=
  {V : Submodule ℂ (Fin (m + 1) → ℂ) // Module.finrank ℂ V = 1}

/-- A projective line in `ℙ^m(ℂ)` (equivalently, an effective irreducible `1`-cycle of degree `1`,
a point of the Chow variety `C_{1, 1}(ℙ^m) = Gr(2, m + 1)`), modeled as a `2`-dimensional
subspace of `ℂ^{m+1}`. -/
abbrev ProjLine (m : ℕ) :=
  {W : Submodule ℂ (Fin (m + 1) → ℂ) // Module.finrank ℂ W = 2}

/-- A homogeneous polynomial `F` defines a smooth irreducible complex projective hypersurface
`X = V(F) ⊆ ℙ^{N+1}(ℂ)` of dimension `N`. -/
def IsSmoothIrredHypersurface (N : ℕ) (F : MvPolynomial (Fin (N + 2)) ℂ) : Prop :=
  (∃ D : ℕ, 1 ≤ D ∧ F.IsHomogeneous D) ∧
  Irreducible F ∧
  ∀ v : Fin (N + 2) → ℂ, v ≠ 0 → MvPolynomial.eval v F = 0 →
    ∃ i : Fin (N + 2), MvPolynomial.eval v (MvPolynomial.pderiv i F) ≠ 0

/-- Membership of a projective point `p ∈ ℙ^{N+1}(ℂ)` in the hypersurface `X = V(F)`. -/
def PointInHypersurface {N : ℕ} (F : MvPolynomial (Fin (N + 2)) ℂ)
    (p : ProjPoint (N + 1)) : Prop :=
  ∀ v : Fin (N + 2) → ℂ, v ∈ p.1 → MvPolynomial.eval v F = 0

/-- Membership of a projective line `L ∈ C_{1, 1}(ℙ^{N+1})` in the Chow/Fano variety
`C_{1, 1}(X)` of lines contained in `X = V(F)`. -/
def LineInHypersurface {N : ℕ} (F : MvPolynomial (Fin (N + 2)) ℂ)
    (L : ProjLine (N + 1)) : Prop :=
  ∀ v : Fin (N + 2) → ℂ, v ∈ L.1 → MvPolynomial.eval v F = 0

/-- The Chow variety `C_{1, 1}(X) \ C_{1, 1}({p})` of lines on `X = V(F)` not completely
contained in `Y = {p}`. -/
def ChowLinesOutsidePoint {N : ℕ} (F : MvPolynomial (Fin (N + 2)) ℂ)
    (p : ProjPoint (N + 1)) : Set (ProjLine (N + 1)) :=
  {L | LineInHypersurface F L ∧ ¬ ∀ q : ProjPoint (N + 1), q.1 ≤ L.1 → q = p}

/-- The subset of `C_{1, 1}(X)` consisting of lines set-theoretically disjoint from `Y = {p}`. -/
def DisjointChowLines {N : ℕ} (F : MvPolynomial (Fin (N + 2)) ℂ)
    (p : ProjPoint (N + 1)) : Set (ProjLine (N + 1)) :=
  {L | LineInHypersurface F L ∧ ¬ (p.1 ≤ L.1)}

/-- The skew-symmetric Plücker coordinate vector `u ∧ v` of a pair of vectors in `ℂ^{m+1}`. -/
def pluckerVec {m : ℕ} (u v : Fin (m + 1) → ℂ) : Fin (m + 1) × Fin (m + 1) → ℂ :=
  fun idx => u idx.1 * v idx.2 - u idx.2 * v idx.1

/-- A polynomial in Plücker coordinates vanishes on a projective line `L ∈ Gr(2, m + 1)`
if it vanishes on `pluckerVec u v` for all `u, v ∈ L`. -/
def VanishesOnLine {m : ℕ} (P : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℂ)
    (L : ProjLine m) : Prop :=
  ∀ u v : Fin (m + 1) → ℂ, u ∈ L.1 → v ∈ L.1 → MvPolynomial.eval (pluckerVec u v) P = 0

/-- A subset `A` is Zariski-dense in `S ⊆ Gr(2, m + 1)` (under the projective Plücker embedding)
if every nonconstant homogeneous Plücker polynomial vanishing on `A` also vanishes on `S`. -/
def IsZariskiDenseIn {m : ℕ} (S A : Set (ProjLine m)) : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℂ),
    1 ≤ k → P.IsHomogeneous k → (∀ L ∈ A, VanishesOnLine P L) → ∀ L ∈ S, VanishesOnLine P L

/-- Affirmative formulation of MathOverflow 432040 for `r = 1`, `d = 1`, smooth irreducible
complex projective hypersurfaces `X ⊆ ℙ^{N+1}(ℂ)` of dimension `N ≥ C₀`, and closed point
subvarieties `Y = {p} ⊆ X` (`codim_X(Y) = N ≥ C₀`) with nonempty disjoint locus. -/
theorem main :
    ∃ C₀ : ℕ, ∀ (N : ℕ), C₀ ≤ N →
      ∀ (F : MvPolynomial (Fin (N + 2)) ℂ), IsSmoothIrredHypersurface N F →
      ∀ (p : ProjPoint (N + 1)), PointInHypersurface F p →
      (DisjointChowLines F p).Nonempty →
      IsZariskiDenseIn (ChowLinesOutsidePoint F p) (DisjointChowLines F p) := by
  sorry

end OMA.S_mo_432040
