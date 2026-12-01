import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.H1
-- Credit: @LiJiaHua1024

/-! Split the uniform bound on `2^n`-Selmer cocycle classes at analytic rank 0
into three arithmetic regimes for an elliptic curve `E` over `ℚ`:
- `H1`: curves with a nontrivial rational 2-torsion point (`∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0`),
  where 2-isogeny descent splits the 2-power Selmer tower;
- `H2`: curves with trivial rational 2-torsion and integral `j`-invariant (`E.«j».den = 1`),
  which have potentially good reduction at every finite prime;
- `H3`: curves with trivial rational 2-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  which have potentially multiplicative reduction at some finite prime. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R2

open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped Classical

/-- Uniform `2^n`-Selmer bound at analytic rank 0 when `E(ℚ)[2] ≠ 0`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    (∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) →
    ∃ B : ℕ, ∀ (n : ℕ)
      (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))),
      (∀ c ∈ S, (∀ P, IsOpen {σ | c σ = P}) ∧
        (∀ σ τ, c (σ * τ) = c σ + Affine.Point.«map» (W' := E) σ.«toAlgHom» (c τ)) ∧
        (∀ σ, 2 ^ n • c σ = 0) ∧
        (∀ (v : InfinitePlace ℚ) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure v.Completion),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure v.Completion)),
            ∀ (τ : Field.absoluteGaloisGroup v.Completion) (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.«toAlgHom» (j x) = j (σ.«toAlgHom» x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).«toAlgHom» P - P) ∧
        (∀ (v : HeightOneSpectrum (𝓞 ℚ))
            (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))),
            ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ))
              (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.«toAlgHom» (j x) = j (σ.«toAlgHom» x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).«toAlgHom» P - P)) →
      (∀ c ∈ S, ∀ d ∈ S,
        (∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 ∧
          ∀ σ, c σ - d σ = Affine.Point.«map» (W' := E) σ.«toAlgHom» T - T) → c = d) →
      S.card ≤ B

/-- Uniform `2^n`-Selmer bound at analytic rank 0 when `E(ℚ)[2] = 0` and `j(E) ∈ ℤ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) → E.«j».den = 1 →
    ∃ B : ℕ, ∀ (n : ℕ)
      (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))),
      (∀ c ∈ S, (∀ P, IsOpen {σ | c σ = P}) ∧
        (∀ σ τ, c (σ * τ) = c σ + Affine.Point.«map» (W' := E) σ.«toAlgHom» (c τ)) ∧
        (∀ σ, 2 ^ n • c σ = 0) ∧
        (∀ (v : InfinitePlace ℚ) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure v.Completion),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure v.Completion)),
            ∀ (τ : Field.absoluteGaloisGroup v.Completion) (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.«toAlgHom» (j x) = j (σ.«toAlgHom» x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).«toAlgHom» P - P) ∧
        (∀ (v : HeightOneSpectrum (𝓞 ℚ))
            (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))),
            ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ))
              (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.«toAlgHom» (j x) = j (σ.«toAlgHom» x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).«toAlgHom» P - P)) →
      (∀ c ∈ S, ∀ d ∈ S,
        (∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 ∧
          ∀ σ, c σ - d σ = Affine.Point.«map» (W' := E) σ.«toAlgHom» T - T) → c = d) →
      S.card ≤ B

/-- Uniform `2^n`-Selmer bound at analytic rank 0 when `E(ℚ)[2] = 0` and `j(E) ∉ ℤ`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) → E.«j».den ≠ 1 →
    ∃ B : ℕ, ∀ (n : ℕ)
      (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))),
      (∀ c ∈ S, (∀ P, IsOpen {σ | c σ = P}) ∧
        (∀ σ τ, c (σ * τ) = c σ + Affine.Point.«map» (W' := E) σ.«toAlgHom» (c τ)) ∧
        (∀ σ, 2 ^ n • c σ = 0) ∧
        (∀ (v : InfinitePlace ℚ) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure v.Completion),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure v.Completion)),
            ∀ (τ : Field.absoluteGaloisGroup v.Completion) (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.«toAlgHom» (j x) = j (σ.«toAlgHom» x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).«toAlgHom» P - P) ∧
        (∀ (v : HeightOneSpectrum (𝓞 ℚ))
            (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))),
            ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ))
              (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.«toAlgHom» (j x) = j (σ.«toAlgHom» x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).«toAlgHom» P - P)) →
      (∀ c ∈ S, ∀ d ∈ S,
        (∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 ∧
          ∀ σ, c σ - d σ = Affine.Point.«map» (W' := E) σ.«toAlgHom» T - T) → c = d) →
      S.card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3.H1 := by
  intro h2tor hjint hjnon E _ L hL h0
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0
  · exact h2tor E L hL h0 ht
  · by_cases hj : E.«j».den = 1
    · exact hjint E L hL h0 ht hj
    · exact hjnon E L hL h0 ht hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R2
