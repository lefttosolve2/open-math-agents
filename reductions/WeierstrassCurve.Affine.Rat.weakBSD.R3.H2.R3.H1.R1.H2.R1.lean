import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1
import Mathlib

-- Reduction of step H2 of R3 H2 R3 H1 R1 (Kummer exact sequence Selmer bound)
-- Credit: @LiJiaHua1024

/-! Split the Kummer exact sequence cardinality bound on finite-level 2^n-Selmer
classes by rational 2-torsion structure of the elliptic curve E over ℚ:
H1: 2-isogeny descent regime — E has a nontrivial rational 2-torsion point.
H2: General 2^n-descent regime — E has trivial rational 2-torsion. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped Classical

/-- Kummer exact sequence Selmer bound for curves over ℚ with nontrivial rational 2-torsion. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Finite E.Point → Finite E.tateShafarevich →
  (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
  ∀ (n : ℕ)
      (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))),
      (∀ c ∈ S, (∀ P, IsOpen {σ | c σ = P}) ∧
        (∀ σ τ, c (σ * τ) = c σ + Affine.Point.«map» (W' := E) σ.toAlgHom (c τ)) ∧
        (∀ σ, 2 ^ n • c σ = 0) ∧
        (∀ (v : InfinitePlace ℚ) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure v.Completion),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure v.Completion)),
            ∀ (τ : Field.absoluteGaloisGroup v.Completion) (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) ∧
        (∀ (v : HeightOneSpectrum (𝓞 ℚ))
            (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))),
            ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ))
              (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P)) →
      (∀ c ∈ S, ∀ d ∈ S,
        (∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 ∧
          ∀ σ, c σ - d σ = Affine.Point.«map» (W' := E) σ.toAlgHom T - T) → c = d) →
      S.card ≤ Nat.card E.Point * Nat.card E.tateShafarevich

/-- Kummer exact sequence Selmer bound for curves over ℚ with trivial rational 2-torsion. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Finite E.Point → Finite E.tateShafarevich →
  (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
  ∀ (n : ℕ)
      (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))),
      (∀ c ∈ S, (∀ P, IsOpen {σ | c σ = P}) ∧
        (∀ σ τ, c (σ * τ) = c σ + Affine.Point.«map» (W' := E) σ.toAlgHom (c τ)) ∧
        (∀ σ, 2 ^ n • c σ = 0) ∧
        (∀ (v : InfinitePlace ℚ) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure v.Completion),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure v.Completion)),
            ∀ (τ : Field.absoluteGaloisGroup v.Completion) (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) ∧
        (∀ (v : HeightOneSpectrum (𝓞 ℚ))
            (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))),
            ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ))
              (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
                Affine.Point.«map» (W' := E) j (c σ) =
                  Affine.Point.«map» (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P)) →
      (∀ c ∈ S, ∀ d ∈ S,
        (∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 ∧
          ∀ σ, c σ - d σ = Affine.Point.«map» (W' := E) σ.toAlgHom T - T) → c = d) →
      S.card ≤ Nat.card E.Point * Nat.card E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1.H2 := by
  intro h1 h2 E _ hp hs n S hS hinj
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E hp hs ht n S hS hinj
  · exact h2 E hp hs ht n S hS hinj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H2_R1
