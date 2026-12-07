import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact

/-!
# MathOverflow 404548: Walsh-Lebesgue type theorem in `ℝ^{2m}` for `m > 1`

A function `φ : ℝ^{2m} → ℝ` is called polyharmonic (of order `m`) if it solves `Δ^m φ = 0`, where
`Δ = ∑ᵢ ∂²/∂xᵢ²` is the Euclidean Laplacian. For `m > 1`, if `Ω` is a bounded connected open domain
in `ℝ^{2m}` with smooth boundary and `ψ` is a nonzero function continuous on `closure Ω` and
polyharmonic in `Ω`, letting `Z_ψ = {x ∈ closure Ω | ψ x = 0}` be its zero set in `closure Ω`, are
the restrictions to `Z_ψ` of the polyharmonic functions in `ℝ^{2m}` always dense in `C^0(Z_ψ)` for
the uniform norm (equivalently, the compact-open topology on the compact space `Z_ψ`)?

Source: https://mathoverflow.net/questions/404548
-/

namespace OMA.S_mo_404548

/-- The Euclidean Laplacian `Δu(x) = ∑ᵢ ∂²u/∂xᵢ²(x)` on `ℝⁿ`. -/
noncomputable def laplacian {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,
    iteratedDeriv 2 (fun t : ℝ => u (x + t • EuclideanSpace.single i (1 : ℝ))) 0

/-- A function `u : ℝ^{2m} → ℝ` is polyharmonic (of order `m`) if it is `C^{2m}` and solves
`Δ^m u = 0` on `ℝ^{2m}`. -/
def IsPolyharmonic (m : ℕ) (u : EuclideanSpace ℝ (Fin (2 * m)) → ℝ) : Prop :=
  ContDiff ℝ (↑(2 * m : ℕ)) u ∧
    ∀ x : EuclideanSpace ℝ (Fin (2 * m)), (laplacian^[m]) u x = 0

/-- A function `ψ : ℝ^{2m} → ℝ` is polyharmonic (of order `m`) in `Ω` if it is `C^{2m}` on `Ω`
and solves `Δ^m ψ = 0` in `Ω`. -/
def IsPolyharmonicOn (m : ℕ) (ψ : EuclideanSpace ℝ (Fin (2 * m)) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (2 * m)))) : Prop :=
  ContDiffOn ℝ (↑(2 * m : ℕ)) ψ Ω ∧ ∀ x ∈ Ω, (laplacian^[m]) ψ x = 0

/-- An open set `Ω ⊆ ℝⁿ` has smooth (`C^∞`) boundary if it admits a global `C^∞` defining function
`ρ : ℝⁿ → ℝ` with `Ω = {x | ρ x < 0}`, `frontier Ω = {x | ρ x = 0}`, and `dρ_x ≠ 0` at every
`x ∈ frontier Ω`. -/
def HasSmoothBoundary {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ (↑(⊤ : ℕ∞)) ρ ∧
      Ω = {x | ρ x < 0} ∧
      frontier Ω = {x | ρ x = 0} ∧
      ∀ x ∈ frontier Ω, fderiv ℝ ρ x ≠ 0

/-- The zero set `Z_ψ = {x ∈ closure Ω | ψ x = 0}` of `ψ` in `closure Ω`. -/
def zeroSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ closure Ω | ψ x = 0}

/-- For every `m > 1`, every bounded domain `Ω ⊆ ℝ^{2m}` with smooth boundary, and every nonzero
function `ψ` continuous on `closure Ω` and polyharmonic in `Ω`, the restrictions to `Z_ψ` of the
polyharmonic functions in `ℝ^{2m}` are dense in `C(Z_ψ, ℝ)`. -/
theorem main :
    ∀ (m : ℕ), 1 < m →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (2 * m)))),
        IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
        ∀ (ψ : EuclideanSpace ℝ (Fin (2 * m)) → ℝ),
          ContinuousOn ψ (closure Ω) → IsPolyharmonicOn m ψ Ω → (∃ x ∈ Ω, ψ x ≠ 0) →
          Dense {g : C(zeroSet Ω ψ, ℝ) |
            ∃ u : EuclideanSpace ℝ (Fin (2 * m)) → ℝ,
              IsPolyharmonic m u ∧ ∀ z : zeroSet Ω ψ, g z = u z.1} := by
  sorry

end OMA.S_mo_404548
