import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# a property of the characters for center of universal enveloping algebra

Source: https://mathoverflow.net/questions/347531

Let `g` be a finite-dimensional simple complex Lie algebra, `h` a Cartan subalgebra of `g`, and
`Ψ` a system of positive roots for `(g, h)`. For `λ ∈ h*`, let `χ_λ : Z(U(g)) → ℂ` be the
Harish-Chandra character of the center `Z(U(g))` of the universal enveloping algebra `U(g)`
associated with `λ` (sending `D ∈ Z(U(g))` to `(λ - ρ)(p)` for the unique `p ∈ U(h)` with
`D - ι_h(p) ∈ n⁻ U(g) + U(g) n⁺`, where `ρ = (1/2) ∑_{α ∈ Ψ} α`).

Question: Does there exist `D ∈ Z(U(g))` such that the map `λ ↦ χ_λ(D)` is injective on the set
of dominant integral elements of `h*`?
-/

open scoped BigOperators

namespace OMA.S_mo_347531

universe u

section Definitions

variable (g : Type u) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]
variable (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

/-- A subset `Ψ` of the nonzero roots `h.root` of `(g, h)` is a system of positive roots if it is
the set of positive roots associated with some base of the root system of `(g, h)`. -/
def IsPositiveRootSystem (Ψ : Set h.root) : Prop :=
  ∃ B : (LieAlgebra.IsKilling.rootSystem h).Base, Ψ = {α | B.IsPos α}

/-- The universal enveloping algebra `U(g)` of `g` over `ℂ`. -/
abbrev EnvAlg : Type u :=
  UniversalEnvelopingAlgebra ℂ g

/-- The center `Z(U(g))` of the universal enveloping algebra `U(g)`. -/
def EnvCenter : Subalgebra ℂ (EnvAlg g) :=
  Subalgebra.center ℂ (EnvAlg g)

/-- The canonical `ℂ`-algebra homomorphism `U(h) →ₐ[ℂ] U(g)` induced by the inclusion `h ↪ g`. -/
noncomputable def cartanToEnv : UniversalEnvelopingAlgebra ℂ h →ₐ[ℂ] EnvAlg g :=
  letI : LieRing (EnvAlg g) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (EnvAlg g) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)

/-- The sum `n⁺ = ⨁_{α ∈ Ψ} g_α` of the positive root spaces of `(g, h)`. -/
noncomputable def posRootSubspace (Ψ : Set h.root) : Submodule ℂ g :=
  ⨆ α ∈ Ψ, (LieModule.genWeightSpace g (α.1 : h → ℂ)).toSubmodule

/-- The sum `n⁻ = ⨁_{α ∈ Ψ} g_{-α}` of the negative root spaces of `(g, h)`. -/
noncomputable def negRootSubspace (Ψ : Set h.root) : Submodule ℂ g :=
  ⨆ α ∈ Ψ, (LieModule.genWeightSpace g (-(α.1 : h → ℂ))).toSubmodule

/-- The subspace `n⁻ U(g) + U(g) n⁺` complementary to `U(h)` in the triangular decomposition
`U(g) = U(h) ⊕ (n⁻ U(g) + U(g) n⁺)`. -/
noncomputable def hcKernel (Ψ : Set h.root) : Submodule ℂ (EnvAlg g) :=
  Submodule.span ℂ
    ({u | ∃ x ∈ negRootSubspace g h Ψ, ∃ v : EnvAlg g,
        u = UniversalEnvelopingAlgebra.ι ℂ x * v} ∪
     {u | ∃ v : EnvAlg g, ∃ y ∈ posRootSubspace g h Ψ,
        u = v * UniversalEnvelopingAlgebra.ι ℂ y})

/-- The half-sum `ρ = (1/2) ∑_{α ∈ Ψ} α ∈ h*` of the positive roots in `Ψ`. -/
noncomputable def halfSumPosRoots (Ψ : Set h.root) : Module.Dual ℂ h :=
  letI : DecidablePred (fun α : h.root => α ∈ Ψ) := Classical.decPred _
  (2 : ℂ)⁻¹ • ∑ α ∈ Finset.univ.filter (fun α : h.root => α ∈ Ψ), (α.1 : h →ₗ[ℂ] ℂ)

/-- The canonical extension of a linear functional `μ ∈ h*` on the abelian Cartan subalgebra `h`
to a `ℂ`-algebra homomorphism `U(h) →ₐ[ℂ] ℂ`. -/
noncomputable def evalWeight (μ : Module.Dual ℂ h) :
    UniversalEnvelopingAlgebra ℂ h →ₐ[ℂ] ℂ :=
  letI : LieRing ℂ := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ
    { toLinearMap := μ
      map_lie' := fun {x y} =>
        ((congrArg μ (LieModule.IsTrivial.trivial x y)).trans (map_zero μ)).trans
          (sub_eq_zero.mpr (mul_comm (μ x) (μ y))).symm }

/-- The Harish-Chandra central character `χ_λ : Z(U(g)) → ℂ` associated with `λ ∈ h*` and `Ψ`:
for the unique `p ∈ U(h)` with `D - ι_h(p) ∈ n⁻ U(g) + U(g) n⁺`, `χ_λ(D) = (λ - ρ)(p)`. -/
noncomputable def harishChandraChar (Ψ : Set h.root) (lam : Module.Dual ℂ h)
    (D : EnvCenter g) : ℂ :=
  letI : Decidable (∃ p : UniversalEnvelopingAlgebra ℂ h,
    D.1 - cartanToEnv g h p ∈ hcKernel g h Ψ) := Classical.dec _
  if hex : ∃ p : UniversalEnvelopingAlgebra ℂ h,
      D.1 - cartanToEnv g h p ∈ hcKernel g h Ψ then
    evalWeight g h (lam - halfSumPosRoots g h Ψ) (Classical.choose hex)
  else 0

/-- A weight `λ ∈ h*` is dominant integral with respect to `Ψ` if `λ(α∨) ∈ ℕ` for all `α ∈ Ψ`. -/
def IsDominantIntegral (Ψ : Set h.root) (lam : Module.Dual ℂ h) : Prop :=
  ∀ α ∈ Ψ, ∃ n : ℕ, lam (LieAlgebra.IsKilling.coroot α.1) = (n : ℂ)

end Definitions

/-- For every finite-dimensional complex simple Lie algebra `g`, Cartan subalgebra `h`, and
positive root system `Ψ`, there exists `D ∈ Z(U(g))` such that `λ ↦ χ_λ(D)` is injective on the
set of dominant integral elements of `h*`. -/
theorem main :
    ∀ (g : Type u) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
      [LieAlgebra.IsSimple ℂ g]
      (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
      (Ψ : Set h.root),
      IsPositiveRootSystem g h Ψ →
      ∃ D : EnvCenter g,
        Set.InjOn (fun lam : Module.Dual ℂ h => harishChandraChar g h Ψ lam D)
          {lam | IsDominantIntegral g h Ψ lam} := by
  sorry

end OMA.S_mo_347531
