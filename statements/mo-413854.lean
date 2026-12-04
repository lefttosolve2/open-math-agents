import Mathlib

/-!
# MathOverflow 413854: Domain of Friedrichs extension of -∂²_r + m r^{-2} on L²(0,∞)

Source: https://mathoverflow.net/questions/413854
Credit: @YevhenDiachenko0

For m ≥ -1/4 put t₊ = (1 + √(1 + 4m))/2 and A = -∂²_r + m r^{-2} acting on L²(0,∞). Let χ be
smooth on (0,∞) with values in [0,1], identically one on (0,1] and vanishing near infinity. The
asker wants a sequence u_n ∈ C_0^∞(0,∞) with
‖u_n - χ r^{t₊}‖²_{L²} + ⟨u_n - χ r^{t₊}, A(u_n - χ r^{t₊})⟩_{L²} → 0
(the open case for the asker is the endpoint m = -1/4; the statement covers every m ≥ -1/4).
Conventions: functions are ℝ → ℝ but only their values on (0,∞) matter. Smoothness means
`ContDiffOn ℝ ∞ _ (Ioi 0)`; u ∈ C_0^∞(0,∞) means in addition that u vanishes on (0,a) ∪ (b,∞)
for some 0 < a ≤ b. Both L² integrals are over (0,∞), A acts on w by r ↦ -w''(r) + m w(r)/r²
(with `deriv (deriv w)`), and r^{t₊} is `Real.rpow`. The statement also asserts that both
integrands are integrable on (0,∞), so the junk value 0 of a non-integrable Bochner integral is
never used.
-/

open scoped ContDiff
open Set Filter Topology MeasureTheory

namespace OMA.S_mo_413854

/-- The exponent `t₊ = (1 + √(1 + 4m))/2`. -/
noncomputable def tplus (m : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * m)) / 2

/-- `u ∈ C_0^∞(0,∞)`: smooth on `(0,∞)` and vanishing on `(0,a) ∪ (b,∞)` for some `0 < a ≤ b`. -/
def IsTestFn (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u (Ioi 0) ∧
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ r : ℝ, 0 < r → (r < a ∨ b < r) → u r = 0

/-- The value at `r` of `A w = -w'' + m r⁻² w`. -/
noncomputable def opA (m : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv w) r + m * w r / r ^ 2

theorem main : ∀ m : ℝ, -1 / 4 ≤ m → ∀ χ : ℝ → ℝ,
    ContDiffOn ℝ ∞ χ (Ioi 0) → (∀ r : ℝ, 0 < r → χ r ∈ Icc (0 : ℝ) 1) →
    (∀ r ∈ Ioc (0 : ℝ) 1, χ r = 1) → (∃ R : ℝ, ∀ r : ℝ, R ≤ r → χ r = 0) →
    ∃ u : ℕ → ℝ → ℝ, (∀ n, IsTestFn (u n)) ∧
      (∀ n, IntegrableOn (fun r => (u n r - χ r * r ^ tplus m) ^ 2) (Ioi 0) ∧
        IntegrableOn (fun r => (u n r - χ r * r ^ tplus m) *
          opA m (fun x => u n x - χ x * x ^ tplus m) r) (Ioi 0)) ∧
      Tendsto (fun n => (∫ r in Ioi 0, (u n r - χ r * r ^ tplus m) ^ 2) +
        ∫ r in Ioi 0, (u n r - χ r * r ^ tplus m) *
          opA m (fun x => u n x - χ x * x ^ tplus m) r) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_413854
