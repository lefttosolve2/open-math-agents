import Mathlib

/-!
# How do I obtain the first fundamental form in terms of the arclength and unit normal of an arbitrary ray in the real plane?

Source: https://mathoverflow.net/questions/288391
Credit: @SirMacke

The question (after Červený, Popov, Pšenčík, Geophys. J. R. astr. Soc. 70 (1982)) asks how the
first fundamental form in ray-centred coordinates `(s, n)` along a ray `Ω` of the wave equation
`u_xx + u_zz = V(x,z)⁻² u_tt` is obtained:
  `dr² = h² ds² + dn²`,  `h = 1 + (n / v) v_n`,  `v(s) = V(s,0)`,  `v_n = [∂V(s,n)/∂n]_{n=0}`.

Formalization choices (standard reading of the source):
* `V : ℝ → ℝ → ℝ` is the velocity `V(x,z)`, positive and `C¹` on the plane.
* The ray `Ω` is `s ↦ (X s, Z s)`, parametrized by arclength (`X'² + Z'² = 1`), `C²`, and is a ray
  of the medium `V`: it satisfies the ray (Fermat/eikonal) equations
  `d/ds (V⁻¹ dx/ds) = ∂(V⁻¹)/∂x`, `d/ds (V⁻¹ dz/ds) = ∂(V⁻¹)/∂z`.
  It is taken defined for all `s ∈ ℝ` (rays of a positive `C¹` medium extend to all `s`).
* The ray-centred coordinate map is `F(s,n) = (X s, Z s) + n • N(s)` with the unit normal
  `N(s) = (-Z'(s), X'(s))`. (The other choice of normal, `-N`, gives the same `h`.)
* `v(s) = V(F(s,0))` and `v_n(s) = ∂/∂n [V(F(s,n))]` at `n = 0`.
* `dr² = h² ds² + dn²` means: for every point `(s,n)` and every tangent vector `(ds, dn)`,
  the Euclidean squared length of `dF_{(s,n)}(ds, dn)` equals `h(s,n)² ds² + dn²`.
-/

namespace OMA.S_mo_288391

/-- The ray-centred coordinate map `F(s,n) = (X s, Z s) + n • (-Z'(s), X'(s))` of the ray `(X, Z)`. -/
noncomputable def rayMap (X Z : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (X p.1 - p.2 * deriv Z p.1, Z p.1 + p.2 * deriv X p.1)

/-- `v(s) = V(s, 0)`: the velocity on the ray, in ray-centred coordinates. -/
noncomputable def vOnRay (V : ℝ → ℝ → ℝ) (X Z : ℝ → ℝ) (s : ℝ) : ℝ :=
  V (rayMap X Z (s, 0)).1 (rayMap X Z (s, 0)).2

/-- `v_n(s) = [∂V(s,n)/∂n]_{n=0}`, with `V(s,n)` the velocity in ray-centred coordinates. -/
noncomputable def vnOnRay (V : ℝ → ℝ → ℝ) (X Z : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (fun n => V (rayMap X Z (s, n)).1 (rayMap X Z (s, n)).2) 0

theorem main : ∀ (V : ℝ → ℝ → ℝ), ContDiff ℝ 1 (Function.uncurry V) → (∀ x z, 0 < V x z) →
    ∀ (X Z : ℝ → ℝ), ContDiff ℝ 2 X → ContDiff ℝ 2 Z →
    (∀ s, deriv X s ^ 2 + deriv Z s ^ 2 = 1) →
    (∀ s, deriv (fun t => deriv X t / V (X t) (Z t)) s =
      deriv (fun x => 1 / V x (Z s)) (X s)) →
    (∀ s, deriv (fun t => deriv Z t / V (X t) (Z t)) s =
      deriv (fun z => 1 / V (X s) z) (Z s)) →
    ∀ s n ds dn : ℝ,
      (fderiv ℝ (rayMap X Z) (s, n) (ds, dn)).1 ^ 2 +
          (fderiv ℝ (rayMap X Z) (s, n) (ds, dn)).2 ^ 2 =
        (1 + n / vOnRay V X Z s * vnOnRay V X Z s) ^ 2 * ds ^ 2 + dn ^ 2 := by
  sorry

end OMA.S_mo_288391
