import Mathlib

/-!
MathOverflow #201331: Is the space `X^α` (completion of `C_0^∞(closure ℝ_+^{N+1})` under
`‖φ‖² = ∫_{ℝ_+^{N+1}} y^{1-α} |∇φ|² dx dy`, `0 < α < 2`) a function space? I.e. does every
Cauchy sequence `(φ_n)` admit `ϕ` with (i) `φ_n → ϕ` a.e. on `ℝ_+^{N+1}` and (ii) weak partial
derivatives `ϕ_{z_j}` with `(φ_n)_{z_j} → ϕ_{z_j}` in `L²(ℝ_+^{N+1}, y^{1-α})`?

Points of `ℝ^{N+1}` are pairs `(x, y) ∈ (Fin N → ℝ) × ℝ`; the open half-space is `{y > 0}`.
Elements of `C_0^∞(closure ℝ_+^{N+1})` are represented by smooth compactly supported functions
on `ℝ^{N+1}` (restricted to the half-space).
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace OMA.S_mo_201331

/-- The coordinate directions `e_1, …, e_N` (for `x`) and `e_{N+1}` (for `y`). -/
def dir (N : ℕ) : Option (Fin N) → (Fin N → ℝ) × ℝ
  | none => (0, 1)
  | some i => (Pi.single i 1, 0)

/-- The open upper half-space `ℝ_+^{N+1} = {(x, y) | y > 0}`. -/
def upper (N : ℕ) : Set ((Fin N → ℝ) × ℝ) := {p | 0 < p.2}

/-- `‖φ‖_{X^α}² = ∫_{ℝ_+^{N+1}} y^{1-α} |∇φ|²`. -/
noncomputable def normSq (N : ℕ) (α : ℝ) (φ : (Fin N → ℝ) × ℝ → ℝ) : ENNReal :=
  ∫⁻ p in upper N, ENNReal.ofReal (p.2 ^ (1 - α) * ∑ j, (fderiv ℝ φ p (dir N j)) ^ 2)

theorem main : ∀ (N : ℕ) (α : ℝ), 0 < α → α < 2 →
    ∀ φ : ℕ → (Fin N → ℝ) × ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) →
      (∀ ε : ENNReal, 0 < ε → ∃ M, ∀ n ≥ M, ∀ m ≥ M, normSq N α (φ n - φ m) < ε) →
      ∃ ϕ : (Fin N → ℝ) × ℝ → ℝ,
        (∀ᵐ p ∂(volume.restrict (upper N)), Tendsto (fun n => φ n p) atTop (𝓝 (ϕ p))) ∧
        ∃ g : Option (Fin N) → (Fin N → ℝ) × ℝ → ℝ,
          (∀ j, ∀ χ : (Fin N → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
            tsupport χ ⊆ upper N →
            ∫ p in upper N, ϕ p * fderiv ℝ χ p (dir N j) = -∫ p in upper N, g j p * χ p) ∧
          (∀ j, Tendsto (fun n => ∫⁻ p in upper N,
            ENNReal.ofReal (p.2 ^ (1 - α) * (fderiv ℝ (φ n) p (dir N j) - g j p) ^ 2))
            atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_201331
