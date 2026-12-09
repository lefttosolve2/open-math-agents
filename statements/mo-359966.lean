import Mathlib

/-!
# Asymptotic behaviour near `0` of solutions to a singular linear ODE system

Source: https://mathoverflow.net/questions/359966

We study the linear ODE system on `(0, ∞)` for `Y : ℝ → Fin n → ℝ` with a constant real
`n × n` matrix `A`:
  `-Y''(r) - r⁻¹ Y'(r) + r⁻² Y(r) + A Y(r) = 0`.

When `A = 0`, every solution is a linear combination of `r⁻¹ e_j` and `r e_j`. For a general
constant matrix `A`, we give the complete near-`0` asymptotic description of the kernel of `L`:
1. Every solution `Y` admits unique vectors `u, v : Fin n → ℝ` with
   `Y(r) = r⁻¹ u + (1 / 2) (r log r) (A u) + r v + O(r³ (1 + |log r|))` as `r → 0⁺`, and
   conversely every pair `(u, v)` is realized by a solution.
2. As a vector in `ℝ^n`, every nonzero solution still behaves at main order near `0⁺` like
   `r⁻¹ u` (`u ≠ 0`) or `r v` (`v ≠ 0`) for every matrix `A`.
3. Componentwise, every solution has each component `Y_i` behaving at main order near `0⁺` like
   `0`, `c r⁻¹`, or `c r` if and only if `A` is diagonal (when `A i j ≠ 0` for `i ≠ j`, there is
   a solution whose `i`-th component has leading order `(1 / 2) A i j · r log r`).
4. In particular, when the first equation has the form
   `-y₁'' - r⁻¹ y₁' + r⁻² y₁ + y₂ = 0`, the ratio `y₂ / y₁` can never satisfy `y₂ ∼ c r⁻³ y₁`
   for any `c ≠ 0`; indeed `r³ y₂(r) / y₁(r) → 0` as `r → 0⁺` for every solution with `y₁ ≢ 0`.
-/

namespace OMA.S_mo_359966

open Filter Topology

/-- `Y : ℝ → Fin n → ℝ` is a `C²` solution on `(0, ∞)` to
`-Y''(r) - r⁻¹ Y'(r) + r⁻² Y(r) + A Y(r) = 0`. -/
def IsSolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Y : ℝ → Fin n → ℝ) : Prop :=
  ContDiffOn ℝ 2 Y (Set.Ioi 0) ∧
    ∀ r : ℝ, 0 < r → ∀ i : Fin n,
      -deriv (deriv (fun t => Y t i)) r - r⁻¹ * deriv (fun t => Y t i) r +
        (r ^ 2)⁻¹ * Y r i + A.mulVec (Y r) i = 0

/-- A scalar function `y : ℝ → ℝ` has `r⁻¹`/`r` main-order behaviour near `0⁺` (or vanishes
identically on `(0, ∞)`). -/
def HasPowerMainOrder (y : ℝ → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → y r = 0) ∨
    (∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun r => r * y r) (𝓝[>] 0) (𝓝 c)) ∨
    (∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun r => r⁻¹ * y r) (𝓝[>] 0) (𝓝 c))

/-- Complete resolution of the near-`0` asymptotic questions in MO 359966 for the constant-matrix
system `-Y'' - r⁻¹ Y' + r⁻² Y + A Y = 0` on `(0, ∞)`. -/
theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (Y : ℝ → Fin n → ℝ),
      IsSolution A Y →
        ∃! uv : (Fin n → ℝ) × (Fin n → ℝ),
          ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i : Fin n,
            |Y r i - r⁻¹ * uv.1 i - (1 / 2) * (r * Real.log r) * A.mulVec uv.1 i - r * uv.2 i| ≤
              C * r ^ 3 * (1 + |Real.log r|)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ),
      ∃ Y : ℝ → Fin n → ℝ, IsSolution A Y ∧
        ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i : Fin n,
          |Y r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i - r * v i| ≤
            C * r ^ 3 * (1 + |Real.log r|)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (Y : ℝ → Fin n → ℝ),
      IsSolution A Y → (∃ r : ℝ, 0 < r ∧ Y r ≠ 0) →
        (∃ u : Fin n → ℝ, u ≠ 0 ∧ Tendsto (fun r => r • Y r) (𝓝[>] 0) (𝓝 u)) ∨
        (∃ v : Fin n → ℝ, v ≠ 0 ∧ Tendsto (fun r => r⁻¹ • Y r) (𝓝[>] 0) (𝓝 v))) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ (Y : ℝ → Fin n → ℝ), IsSolution A Y → ∀ i : Fin n, HasPowerMainOrder (fun r => Y r i)) ↔
        ∀ i j : Fin n, i ≠ j → A i j = 0) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
      let i0 : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
      let i1 : Fin n := ⟨1, lt_of_lt_of_le Nat.one_lt_two hn⟩
      A i0 i1 = 1 → (∀ j : Fin n, j ≠ i1 → A i0 j = 0) →
      ∀ (Y : ℝ → Fin n → ℝ), IsSolution A Y → (∃ r : ℝ, 0 < r ∧ Y r i0 ≠ 0) →
        Tendsto (fun r => r ^ 3 * Y r i1 / Y r i0) (𝓝[>] 0) (𝓝 0)) := by
  sorry

end OMA.S_mo_359966
