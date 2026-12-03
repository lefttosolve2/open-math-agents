import Mathlib

/-!
# MathOverflow 288391: first fundamental form in ray-centred coordinates

Source: https://mathoverflow.net/questions/288391
Credit: @YevhenDiachenko0

Červený–Popov–Pšenčík parametrize the plane near a ray `Ω` of the wave equation with velocity
`V(x, z)` by the arclength `s` along `Ω` and the distance `n` along the unit normal, and state
`dr² = h² ds² + dn²` with `h = 1 + (n / v) v_n`, `v(s) = V(s, 0)`, `v_n = ∂V(s, n)/∂n` at `n = 0`.
The asker asks how this is obtained; we state the formula. As in the paper, `Ω` is a ray of the
medium, i.e. a solution of the ray equations below (for a general curve `h` would be `1 - κ n`).

Conventions. `V : ℝ × ℝ → ℝ` is `C¹` and positive. The ray `s ↦ (x s, z s)` is `C²`, parametrized
by arclength (`x'² + z'² = 1`), and satisfies the ray equations
`d/ds ((1/V) dx/ds) = ∂(1/V)/∂x`, `d/ds ((1/V) dz/ds) = ∂(1/V)/∂z`. The coordinate map is
`F(s, n) = (x s, z s) + n · (-z' s, x' s)` (normal `N = (-z', x')`; the formula does not depend on
this choice of orientation). The first fundamental form of `F` is given by the three dot
products `F_s·F_s = h²`, `F_s·F_n = 0`, `F_n·F_n = 1`, where `V(s, n)` means `V(F(s, n))`.
-/

namespace OMA.S_mo_288391

/-- First coordinate of `F(s, n)`. -/
noncomputable def Fx (x z : ℝ → ℝ) (s n : ℝ) : ℝ := x s - n * deriv z s

/-- Second coordinate of `F(s, n)`. -/
noncomputable def Fz (x z : ℝ → ℝ) (s n : ℝ) : ℝ := z s + n * deriv x s

theorem main : ∀ (V : ℝ × ℝ → ℝ) (x z : ℝ → ℝ),
    ContDiff ℝ 1 V → (∀ p, 0 < V p) → ContDiff ℝ 2 x → ContDiff ℝ 2 z →
    (∀ s, deriv x s ^ 2 + deriv z s ^ 2 = 1) →
    (∀ s, deriv (fun t => (V (x t, z t))⁻¹ * deriv x t) s
        = fderiv ℝ (fun p => (V p)⁻¹) (x s, z s) (1, 0)) →
    (∀ s, deriv (fun t => (V (x t, z t))⁻¹ * deriv z t) s
        = fderiv ℝ (fun p => (V p)⁻¹) (x s, z s) (0, 1)) →
    ∀ s n : ℝ,
      let h := 1 + n / V (x s, z s) * deriv (fun m => V (Fx x z s m, Fz x z s m)) 0
      deriv (fun t => Fx x z t n) s ^ 2 + deriv (fun t => Fz x z t n) s ^ 2 = h ^ 2 ∧
      deriv (fun t => Fx x z t n) s * deriv (fun m => Fx x z s m) n
        + deriv (fun t => Fz x z t n) s * deriv (fun m => Fz x z s m) n = 0 ∧
      deriv (fun m => Fx x z s m) n ^ 2 + deriv (fun m => Fz x z s m) n ^ 2 = 1 := by
  sorry

end OMA.S_mo_288391
