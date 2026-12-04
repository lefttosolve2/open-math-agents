import Mathlib

/-!
# MathOverflow 228526: Is central extension of a group equivalent to a bundle with gauge field?

Source: https://mathoverflow.net/questions/228526
Credit: @YevhenDiachenko0

The post writes a central extension of `G` by `U(1)` as `G × U(1)` with product
`(g, e^{iα}) * (h, e^{iβ}) = (gh, e^{i(θ(g,h)+α+β)})`. Phases are modelled by `Real.Angle`
(the reals mod `2π`), so `θ : G → G → Real.Angle`; `θ` is required to make this product
associative (`IsCocycle`). A gauge transformation by `ρ : G → Real.Angle` replaces `θ(g,h)` by
`θ(g,h) + ρ(g) + ρ(h) - ρ(gh)`, exactly as written in the post (the opposite sign convention gives
the same statement, since `ρ` ranges over all functions). For a loop `g₁ g₂ ⋯ g_N = 1` the post
defines `∮θ = ∑_{n=1}^N θ(g₀ g₁ ⋯ g_{n-1}, gₙ)` with `g₀ = 1`, and for commuting `g, h` the
special case `θ(1,g) + θ(g,h) + θ(gh,g⁻¹) + θ(ghg⁻¹,h⁻¹)`; it asserts both are gauge invariant.
`main` says that at least one of the two invariance claims holds (equality taken mod `2π`).
-/

namespace OMA.S_mo_228526

/-- The cocycle (associativity) condition on `θ`: the twisted product
`(g, α) * (h, β) = (g * h, θ g h + α + β)` on `G × U(1)` is associative. -/
def IsCocycle {G : Type} [Group G] (θ : G → G → Real.Angle) : Prop :=
  ∀ g h k : G, θ g h + θ (g * h) k = θ h k + θ g (h * k)

/-- The gauge transformation of `θ` by `ρ`, as written in the post:
`θ(g,h) ↦ θ(g,h) + ρ(g) + ρ(h) - ρ(gh)`. -/
noncomputable def gaugeTransform {G : Type} [Group G] (θ : G → G → Real.Angle) (ρ : G → Real.Angle) :
    G → G → Real.Angle :=
  fun g h => θ g h + ρ g + ρ h - ρ (g * h)

/-- `loopAux θ p [g₁, …, g_N] = ∑ₙ θ(p g₁ ⋯ g_{n-1}, gₙ)`. -/
noncomputable def loopAux {G : Type} [Group G] (θ : G → G → Real.Angle) : G → List G → Real.Angle
  | _, [] => 0
  | p, g :: l => θ p g + loopAux θ (p * g) l

/-- The post's loop integral `∮θ = ∑_{n=1}^N θ(g₀ g₁ ⋯ g_{n-1}, gₙ)` with `g₀ = 1`. -/
noncomputable def loopIntegral {G : Type} [Group G] (θ : G → G → Real.Angle) (l : List G) : Real.Angle :=
  loopAux θ 1 l

/-- The post's integral around the commutator loop of `g, h`:
`θ(1,g) + θ(g,h) + θ(gh,g⁻¹) + θ(ghg⁻¹,h⁻¹)`. -/
noncomputable def commIntegral {G : Type} [Group G] (θ : G → G → Real.Angle) (g h : G) : Real.Angle :=
  θ 1 g + θ g h + θ (g * h) g⁻¹ + θ (g * h * g⁻¹) h⁻¹

theorem main :
    (∀ (G : Type) [Group G] (θ : G → G → Real.Angle) (ρ : G → Real.Angle) (g h : G),
        IsCocycle θ → g * h = h * g → commIntegral (gaugeTransform θ ρ) g h = commIntegral θ g h) ∨
    (∀ (G : Type) [Group G] (θ : G → G → Real.Angle) (ρ : G → Real.Angle) (l : List G),
        IsCocycle θ → l.prod = 1 → loopIntegral (gaugeTransform θ ρ) l = loopIntegral θ l) := by
  sorry

end OMA.S_mo_228526
