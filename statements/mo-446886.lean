import Mathlib

open scoped BigOperators

namespace OMA.S_mo_446886

/-- Given a seed sequence `s₁ : ℕ → ℝ` and parameters `p : ℕ` and `r : ℝ`, the Method 2
transformed sequence
`s₂(m) = C(2m, m) * ∑_{n=0}^m r^(m - p*n) * C(m, p*n) * C(2*p*n, p*n)⁻¹ * s₁(n)`. -/
noncomputable def piezasSeq (s₁ : ℕ → ℝ) (p : ℕ) (r : ℝ) (m : ℕ) : ℝ :=
  (Nat.choose (2 * m) m : ℝ) *
    ∑ n ∈ Finset.range (m + 1),
      r ^ (m - p * n) * (Nat.choose m (p * n) : ℝ) *
        ((Nat.choose (2 * p * n) (p * n) : ℝ))⁻¹ * s₁ n

/-- The constant shift `D₂ = 2 * r * (A / p - 2 * B) / C^(1 / p)` in the Method 2 series
transformation. -/
noncomputable def piezasShift (p : ℕ) (r A B C : ℝ) : ℝ :=
  2 * r * (A / (p : ℝ) - 2 * B) / C ^ ((1 : ℝ) / (p : ℝ))

/-- A real evaluation point `x` lies strictly within the radius of convergence of the power
series `∑ n, s n * z ^ n`. -/
def WithinRadiusOfConvergence (s : ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ R : ℝ, |x| < R ∧ Summable (fun n : ℕ => |s n| * R ^ n)

/-- Does the Method 2 series transformation hold for every positive integer `p`, every real
parameter `r`, all real constants `A, B, C` with `C > 0` and `C^(1/p) + 4*r ≠ 0`, and every seed
sequence `s₁ : ℕ → ℝ` whenever both `1 / C` and `1 / (C^(1/p) + 4*r)` lie strictly within the
radii of convergence of the respective power series? -/
theorem main :
    ∀ (p : ℕ), 0 < p →
    ∀ (r A B C : ℝ), 0 < C → C ^ ((1 : ℝ) / (p : ℝ)) + 4 * r ≠ 0 →
    ∀ s₁ : ℕ → ℝ,
      WithinRadiusOfConvergence s₁ (1 / C) →
      WithinRadiusOfConvergence (piezasSeq s₁ p r) (1 / (C ^ ((1 : ℝ) / (p : ℝ)) + 4 * r)) →
      (∑' n : ℕ, s₁ n * (A * (n : ℝ) + B) / C ^ n) =
        (C ^ ((1 : ℝ) / (p : ℝ)) / (C ^ ((1 : ℝ) / (p : ℝ)) + 4 * r)) ^ ((3 : ℝ) / 2) *
          ∑' m : ℕ,
            piezasSeq s₁ p r m *
              (A / (p : ℝ) * (m : ℝ) + B - piezasShift p r A B C) /
              (C ^ ((1 : ℝ) / (p : ℝ)) + 4 * r) ^ m := by
  sorry

end OMA.S_mo_446886
