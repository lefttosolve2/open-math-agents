import Mathlib

/-!
# How to obtain a faithful representation of $\pi_{1}(\Sigma_{2})$ into ${\rm PSL}(2,\mathbb{Z}[i])$?

Source: https://mathoverflow.net/questions/223365 (posed by Haimiao Chen, gt.geometric-topology)

The source asks how to obtain a faithful representation of $\pi_1(\Sigma_2)$ into
$\mathrm{PSL}(2,\mathbb{Z}[i])$, where $\Sigma_2$ is the closed orientable surface of genus 2.
The question proper is: "Does there exist such a representation?"

Which part is stated. `main` says that there exists a faithful representation, i.e. an injective
group homomorphism from $\pi_1(\Sigma_2)$ to $\mathrm{PSL}(2,\mathbb{Z}[i])$. This is the existence
question the source asks; the title's "how to obtain" is a request for a method and is not stated
separately.

Conventions.
- $\pi_1(\Sigma_2)$ is given by its standard presentation
  $\langle a_1, b_1, a_2, b_2 \mid [a_1,b_1][a_2,b_2] = 1 \rangle$, with generators `of 0`, `of 1`,
  `of 2`, `of 3` of the free group on `Fin 4`. Mathlib has no fundamental group of a closed surface,
  and this presentation is the standard description of that group.
- $\mathbb{Z}[i]$ is Mathlib's `GaussianInt`.
- $\mathrm{PSL}(2,\mathbb{Z}[i])$ is $\mathrm{SL}(2,\mathbb{Z}[i])$ modulo its centre, Mathlib's
  `Matrix.ProjectiveSpecialLinearGroup (Fin 2) GaussianInt`.
- "Representation" is a group homomorphism and "faithful" means injective.
-/

namespace OMA.S_mo_223365

/-- The surface relator `[a₁,b₁][a₂,b₂]` in the free group on four generators, where
`a₁ = of 0`, `b₁ = of 1`, `a₂ = of 2`, `b₂ = of 3`. -/
def genus2Relator : FreeGroup (Fin 4) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ *
    (FreeGroup.of 2 * FreeGroup.of 3 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 3)⁻¹)

/-- The fundamental group of the closed orientable surface of genus 2, given by its standard
presentation `⟨a₁, b₁, a₂, b₂ | [a₁,b₁][a₂,b₂] = 1⟩`. -/
abbrev Pi1Sigma2 : Type := PresentedGroup ({genus2Relator} : Set (FreeGroup (Fin 4)))

/-- MathOverflow 223365: does there exist a faithful representation of `π₁(Σ₂)` into
`PSL(2, ℤ[i])`, i.e. an injective group homomorphism `π₁(Σ₂) →* PSL(2, ℤ[i])`? -/
theorem main :
    ∃ ρ : Pi1Sigma2 →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) GaussianInt,
      Function.Injective ρ := by
  sorry

end OMA.S_mo_223365
