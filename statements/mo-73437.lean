import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Decay for spatially discrete parabolic equations with non-constant non-self-adjoint coefficients

Source: https://mathoverflow.net/questions/73437

Consider the uniformly parabolic lattice differential equation on `ℤ²`
`u̇_{n,m} = α_{n,m}(u_{n+1,m} - u_{n,m}) + β_{n,m}(u_{n-1,m} - u_{n,m})`
`        + γ_{n,m}(u_{n,m+1} - u_{n,m}) + δ_{n,m}(u_{n,m-1} - u_{n,m})`,
where `α, β, γ, δ` are uniformly bounded above and below by positive constants. The question asks
whether bounded global solutions on `[0, ∞)` with initial data in `ℓ¹(ℤ²)` necessarily approach
zero as `t → ∞` (formulated pointwise at each lattice site, which is implied by `ℓᵖ` decay for any
`1 ≤ p ≤ ∞`).
-/

namespace OMA.S_mo_73437

open Filter Set

/-- Nearest-neighbor coupling coefficients `(α, β, γ, δ)` on the planar integer lattice `ℤ²`. -/
structure LatticeCoeffs where
  α : ℤ → ℤ → ℝ
  β : ℤ → ℤ → ℝ
  γ : ℤ → ℤ → ℝ
  δ : ℤ → ℤ → ℝ

/-- Uniform positive lower and upper bounds on all four lattice coefficients across `ℤ²`. -/
def IsUniformlyParabolic (c : LatticeCoeffs) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
    ∀ n k : ℤ,
      (m ≤ c.α n k ∧ c.α n k ≤ M) ∧
      (m ≤ c.β n k ∧ c.β n k ≤ M) ∧
      (m ≤ c.γ n k ∧ c.γ n k ≤ M) ∧
      (m ≤ c.δ n k ∧ c.δ n k ≤ M)

/-- Right-hand side of the spatially discrete parabolic equation (1) at site `(n, k) ∈ ℤ²`. -/
def latticeRHS (c : LatticeCoeffs) (v : ℤ → ℤ → ℝ) (n k : ℤ) : ℝ :=
  c.α n k * (v (n + 1) k - v n k) + c.β n k * (v (n - 1) k - v n k) +
    c.γ n k * (v n (k + 1) - v n k) + c.δ n k * (v n (k - 1) - v n k)

/-- Membership of a lattice profile `v : ℤ → ℤ → ℝ` in `ℓ¹(ℤ²)`. -/
def InL1 (v : ℤ → ℤ → ℝ) : Prop :=
  Summable (fun p : ℤ × ℤ => |v p.1 p.2|)

/-- A uniformly bounded global solution `u : [0, ∞) → (ℤ² → ℝ)` of equation (1). -/
def IsBoundedSolution (c : LatticeCoeffs) (u : ℝ → ℤ → ℤ → ℝ) : Prop :=
  (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ n k : ℤ, |u t n k| ≤ B) ∧
  ∀ t : ℝ, 0 ≤ t → ∀ n k : ℤ,
    HasDerivWithinAt (fun s : ℝ => u s n k) (latticeRHS c (u t) n k) (Ici 0) t

theorem main :
    ∀ (c : LatticeCoeffs) (u : ℝ → ℤ → ℤ → ℝ),
      IsUniformlyParabolic c →
      IsBoundedSolution c u →
      InL1 (u 0) →
      ∀ n k : ℤ, Tendsto (fun t : ℝ => u t n k) atTop (nhds 0) := by
  sorry

end OMA.S_mo_73437
