import Mathlib

/-!
# Spherical harmonics expansion

Source: https://mathoverflow.net/questions/360147
Credit: @zhoubobby

The source: every `f ∈ L²(S²)` has the Laplace series `f = ∑_{ℓ ≥ 0} ∑_{|m| ≤ ℓ} f_ℓ^m Y_ℓ^m`, with
convergence of the partial sums `S_N f = ∑_{ℓ ≤ N} ∑_{|m| ≤ ℓ} f_ℓ^m Y_ℓ^m` in `L²` (surface measure
`sin θ dθ dφ`). Question: do the partial sums `S_N f` also converge to `f` pointwise almost everywhere?

How the notions are expressed here.
* `S²` is the unit sphere of `EuclideanSpace ℝ (Fin 3)` with the measure `volume.toSphere`, a constant
  multiple of the surface measure `sin θ dθ dφ`; "almost everywhere", `L²` and orthogonality do not
  change under this rescaling.
* The `f_ℓ^m` are the `L²` coefficients of `f` in the orthonormal basis `Y_ℓ^m`, so `S_N f` is the
  orthogonal projection of `f` in `L²(S²)` onto `H_N = span {Y_ℓ^m : ℓ ≤ N}`.
* Classical fact used for the translation: `H_N` is exactly the space of restrictions to `S²` of
  complex polynomials in `x₁, x₂, x₃` of total degree `≤ N` (the `Y_ℓ^m` are the restrictions of the
  homogeneous harmonic polynomials of degree `ℓ`, and every polynomial of degree `≤ N` restricts to
  a sum of such with `ℓ ≤ N`).
* So `S_N f` is the restriction of a polynomial `P_N` of degree `≤ N` with `f - P_N ⟂ q` in `L²` for
  every polynomial `q` of degree `≤ N`. Such `P_N` exist, and their restrictions are unique, so
  quantifying over every such sequence `P` states the claim about `S_N f`.
-/

namespace OMA.S_mo_360147

open MeasureTheory Filter Topology

/-- The unit sphere `S² ⊆ ℝ³`. -/
abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The measure on `S²` (a constant multiple of surface measure). -/
noncomputable abbrev σ : Measure S2 := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- The value at `x ∈ S²` of a complex polynomial in the three coordinates. -/
noncomputable def ev (p : MvPolynomial (Fin 3) ℂ) (x : S2) : ℂ :=
  MvPolynomial.eval (fun i => ((x : EuclideanSpace ℝ (Fin 3)) i : ℂ)) p

/-- `P` restricts to the `L²` orthogonal projection of `f` onto the polynomials of degree `≤ N`,
i.e. onto `span {Y_ℓ^m : ℓ ≤ N}`: `P` has degree `≤ N` and `f - P` is orthogonal to every
polynomial of degree `≤ N`. -/
def IsPartialSum (f : S2 → ℂ) (N : ℕ) (P : MvPolynomial (Fin 3) ℂ) : Prop :=
  P.totalDegree ≤ N ∧
    ∀ q : MvPolynomial (Fin 3) ℂ, q.totalDegree ≤ N →
      ∫ x, (starRingEnd ℂ) (ev q x) * (f x - ev P x) ∂σ = 0

/-- Question: for every `f ∈ L²(S²)`, the partial sums `S_N f` of its spherical harmonics expansion
converge to `f` almost everywhere. -/
theorem main : ∀ f : S2 → ℂ, MemLp f 2 σ →
    ∀ P : ℕ → MvPolynomial (Fin 3) ℂ, (∀ N, IsPartialSum f N (P N)) →
      ∀ᵐ x ∂σ, Tendsto (fun N => ev (P N) x) atTop (𝓝 (f x)) := by
  sorry

end OMA.S_mo_360147
