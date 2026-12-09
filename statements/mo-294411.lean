import Mathlib

/-!
# Periodicity of density of laminated lattices

Source: https://mathoverflow.net/questions/294411
Credit: @SirMacke

The source (following Conway and Sloane, *Sphere Packings, Lattices and Groups*, ch. 6) defines:

* `X_d`: the `d`-dimensional Euclidean lattices in which every two points are at distance `≥ 2`;
* `𝓛₀ = {Λ₀}`, the one-point lattice;
* `𝓛_{n+1}`: among the lattices `Λ_{n+1} ∈ X_{n+1}` into which some `Λₙ ∈ 𝓛ₙ` embeds
  isometrically, those of maximal density, i.e. of minimal determinant;
* `λₙ`: the determinant of the lattices in `𝓛ₙ`.

Conway and Sloane prove `λ_{24+n} = 2^{-n} λₙ` for `0 ≤ n ≤ 24`; the question asks whether
this first identity holds for all `n ∈ ℕ`.

Conventions:
* A lattice in dimension `d` is a discrete full-rank `ℤ`-submodule of `EuclideanSpace ℝ (Fin d)`
  (Mathlib's `IsZLattice`).
* The determinant of a lattice is its Gram determinant, which equals the square of its covolume
  for the Lebesgue measure (`ZLattice.covolume`).
* "`Λₙ` isometrically embedded in `Λ_{n+1}`" is read as: some linear isometry
  `ℝⁿ → ℝ^{n+1}` maps `Λₙ` into `Λ_{n+1}`. Any distance-preserving group embedding of a full-rank
  lattice extends uniquely to such a linear isometry.
* The source also restates the identity as `f(24+n) = f(n)` for an auxiliary function
  `f(n) = log₂ λₙ + n(24-n)/96`. That restatement matches the identity only if `λₙ` there means the
  center density `det^{-1/2}`, not the determinant. We therefore state the identity in its
  primary form, in terms of determinants: `λ_{24+n} = 2^{-n} λₙ`. This form agrees with the known
  values `λ₀ = λ₂₄ = 1`, `λ₁ = λ₂₃ = 4` and `λ₂₅ = 2`.
* The statement also asserts that every `𝓛ₙ` involved is nonempty, so that `λₙ` is defined and the
  identity is not vacuous.
-/

namespace OMA.S_mo_294411

/-- Euclidean space of dimension `d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `L ∈ X_d`: a lattice (discrete, spanning) in `ℝ^d` whose points are pairwise at distance
`≥ 2`, i.e. whose nonzero vectors all have norm `≥ 2`. -/
def IsPackingLattice {d : ℕ} (L : Submodule ℤ (E d)) : Prop :=
  (∃ _ : DiscreteTopology L, IsZLattice ℝ L) ∧ ∀ x ∈ L, x ≠ 0 → 2 ≤ ‖x‖

/-- The determinant (Gram determinant) of a lattice: the square of its covolume. -/
noncomputable def latticeDet {d : ℕ} (L : Submodule ℤ (E d)) : ℝ :=
  ZLattice.covolume L ^ 2

/-- The sets `𝓛ₙ` of laminated lattices. -/
def laminated : (n : ℕ) → Set (Submodule ℤ (E n))
  | 0 => {⊥}
  | n + 1 =>
    let C : Set (Submodule ℤ (E (n + 1))) :=
      {L | IsPackingLattice L ∧
        ∃ M ∈ laminated n, ∃ φ : E n →ₗᵢ[ℝ] E (n + 1), ∀ x ∈ M, φ x ∈ L}
    {L | L ∈ C ∧ ∀ L' ∈ C, latticeDet L ≤ latticeDet L'}

/-- Does `λ_{24+n} = 2^{-n} λₙ` hold for every `n ∈ ℕ`? -/
theorem main :
    ∀ n : ℕ, (laminated n).Nonempty ∧ (laminated (24 + n)).Nonempty ∧
      ∀ L ∈ laminated (24 + n), ∀ M ∈ laminated n,
        latticeDet L = (2 : ℝ) ^ (-(n : ℤ)) * latticeDet M := by
  sorry

end OMA.S_mo_294411
