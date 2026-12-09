import Mathlib

/-!
# Modified Wigner semicircle law

Source: https://mathoverflow.net/questions/288165
Credit: @SirMacke

The Wigner semicircle law states that for a random GOE matrix `M^N ∈ ℝ^{N×N}` and any
`f ∈ C^b(ℝ)`, `lim_N (1/N) E^{GOE}(∑_{λ eigenvalue of M^N} f(λ)) = ∫ f(λ) ρ(λ) dλ`, where `ρ` is
the semicircle density. The question asks about
`lim_N (1/N) E^{GOE}(∑_{λ eigenvalue of M^N} 1_{λ₀ > x} f(λ))`, where `λ₀` is the smallest
eigenvalue of `M^N`: "Is there still a limiting distribution?"

Formalization notes:
* GOE: a real symmetric `N × N` matrix whose entries `M i j` with `i ≤ j` are independent
  centered Gaussians, of variance `1/N` off the diagonal and `2/N` on the diagonal (density
  proportional to `exp (-(N/4) tr M²)`; the semicircle is then supported on `[-2, 2]`). The
  existence question below does not depend on this choice of scaling.
* The eigenvalues of `M^N`, with multiplicity, are the roots of its characteristic polynomial
  (a real symmetric matrix has only real eigenvalues, so `charpoly.roots` has `N` elements).
  `1_{λ₀ > x}` is the event that every eigenvalue exceeds `x`.
* "A limiting distribution" is read as: for each fixed `x`, there is a finite measure `ν` on `ℝ`
  such that for every bounded continuous `f` the normalized expectation converges to `∫ f dν`.
* The EDIT in the question proposes the value `ν = 1_{x ≤ -R} · ρ(λ) dλ`; that formula is not
  part of this statement (at `x = -R` the probability that `λ₀ > -R` does not tend to `0` or `1`
  under the usual Tracy-Widom edge behaviour, so the proposed formula is doubtful exactly there).
-/

namespace OMA.S_mo_288165

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction

/-- Indices `(i, j)` with `i ≤ j`: the independent entries of a symmetric matrix. -/
abbrev UpperIdx (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2}

/-- Variance of the GOE entry at `(i, j)`: `2/N` on the diagonal, `1/N` off it. -/
noncomputable def goeVar (N : ℕ) (p : UpperIdx N) : NNReal :=
  if p.1.1 = p.1.2 then 2 / (N : NNReal) else 1 / (N : NNReal)

/-- The law of the independent entries of an `N × N` GOE matrix. -/
noncomputable def goeMeasure (N : ℕ) : Measure (UpperIdx N → ℝ) :=
  Measure.pi fun p => gaussianReal 0 (goeVar N p)

/-- The symmetric matrix built from its upper-triangular entries. -/
def goeMatrix (N : ℕ) (ω : UpperIdx N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if h : i ≤ j then ω ⟨(i, j), h⟩ else ω ⟨(j, i), le_of_lt (not_le.mp h)⟩

/-- The eigenvalues of the matrix, with multiplicity. -/
noncomputable def eigs (N : ℕ) (ω : UpperIdx N → ℝ) : Multiset ℝ :=
  (goeMatrix N ω).charpoly.roots

/-- `∑_{λ eigenvalue} 1_{λ₀ > x} f(λ)`, with `λ₀` the smallest eigenvalue. -/
noncomputable def truncatedLinearStatistic (N : ℕ) (x : ℝ) (f : ℝ → ℝ)
    (ω : UpperIdx N → ℝ) : ℝ :=
  if ∀ μ ∈ eigs N ω, x < μ then ((eigs N ω).map f).sum else 0

theorem main : ∀ x : ℝ, ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
    ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
          ∫ ω, truncatedLinearStatistic N x f ω ∂goeMeasure N)
        atTop (𝓝 (∫ μ, f μ ∂ν)) := by
  sorry

end OMA.S_mo_288165
