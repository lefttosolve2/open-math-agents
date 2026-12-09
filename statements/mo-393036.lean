import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Fundamental group of the complement of some quadric cones

Source: https://mathoverflow.net/questions/393036

Consider the domain `Ω = ℂ⁴ \ {z₀ (z₁² + z₂² + z₃²) = 0}` and the map
`F : Ω → ℂℙ¹` given by `F(z₀, z₁, z₂, z₃) = [z₀² : z₁² + z₂² + z₃²]`.
For distinct `a₁, ..., aₖ ∈ ℝ_{>0}`, define
`U = ℂℙ¹ \ {[1 : 0], [0 : 1], [1 : a₁], ..., [1 : aₖ]}` and `X = F⁻¹(U)`.
Is the fundamental group `π₁(X)` isomorphic to `ℤ × F_{k+1}`?
-/

namespace OMA.S_mo_393036

/-- The domain `Ω = ℂ⁴ \ {z₀ (z₁² + z₂² + z₃²) = 0}`. -/
def omegaDomain : Set (Fin 4 → ℂ) :=
  {z | z 0 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) ≠ 0}

/-- The map `F : Ω → ℂℙ¹` sending `(z₀, z₁, z₂, z₃)` to `[z₀² : z₁² + z₂² + z₃²]`. -/
noncomputable def quadricMap (z : omegaDomain) : Projectivization ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ ![z.1 0 ^ 2, z.1 1 ^ 2 + z.1 2 ^ 2 + z.1 3 ^ 2]
    (fun h ↦ z.2 (mul_eq_zero_of_left (eq_zero_of_pow_eq_zero (congr_fun h 0)) _))

/-- The punctured projective line `U = ℂℙ¹ \ {[1 : 0], [0 : 1], [1 : a₁], ..., [1 : aₖ]}`. -/
def puncturedLine {k : ℕ} (a : Fin k → ℝ) : Set (Projectivization ℂ (Fin 2 → ℂ)) :=
  ({Projectivization.mk ℂ ![1, 0] (fun h ↦ one_ne_zero (congr_fun h 0)),
    Projectivization.mk ℂ ![0, 1] (fun h ↦ one_ne_zero (congr_fun h 1))} ∪
    Set.range (fun i : Fin k ↦
      Projectivization.mk ℂ ![1, (a i : ℂ)] (fun h ↦ one_ne_zero (congr_fun h 0))))ᶜ

/-- The preimage `X = F⁻¹(U)` inside `Ω`. -/
def quadricConeComplement {k : ℕ} (a : Fin k → ℝ) : Set omegaDomain :=
  quadricMap ⁻¹' puncturedLine a

theorem main :
    ∀ (k : ℕ) (a : Fin k → ℝ),
      (∀ i, 0 < a i) →
      Function.Injective a →
      ∀ x₀ : quadricConeComplement a,
        Nonempty (FundamentalGroup (quadricConeComplement a) x₀ ≃*
          Multiplicative ℤ × FreeGroup (Fin (k + 1))) := by
  sorry

end OMA.S_mo_393036
