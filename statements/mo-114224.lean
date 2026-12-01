import Mathlib

/-!
# convex combination of two covariance estimates

Source: https://mathoverflow.net/questions/114224 (Pierre Robert)
Credit: @lwcfr

The question. Ledoit and Wolf regularize the sample covariance `Ŝ` of a true `p × p` covariance
`R` by `(1 - ρ) Ŝ + ρ I` and choose `ρ` "in a quadratic mean sense": `ρ` minimizes the expected
squared Frobenius error `E ‖(1 - ρ) Ŝ + ρ I - R‖²`, and this optimal `ρ` depends on `R`. The author
has two estimates `Ŝ₁`, `Ŝ₂` and forms the convex combination `Ŝ = (1 - ρ) Ŝ₁ + ρ Ŝ₂`. They ask:
"In the regularization framework of, e.g., LW, is it important that one shrink towards the
identity? Or will the general framework hold true for a convex combination of two arbitrary
matrices?"

What is stated. The quadratic-mean optimality step of that framework, for two arbitrary random
matrices in place of `Ŝ` and `I`: with `A = Ŝ₁ - R` and `D = Ŝ₁ - Ŝ₂`, the expected squared
Frobenius error of `(1 - ρ) Ŝ₁ + ρ Ŝ₂` over `ρ ∈ [0, 1]` is minimized at
`ρ* = clamp (E⟨A, D⟩ / E‖D‖²)` to `[0, 1]`, exactly as for the identity target. No property of the
identity is assumed: `Ŝ₂` is any square-integrable random matrix.

Not stated: the asymptotic consistency of a bona fide estimator of `ρ*` (Ledoit–Wolf's second
step), which needs a model for how `N` and `p` grow and is not specified in the question.
-/

namespace OMA.S_mo_114224

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

/-- The Frobenius inner product `⟨A, B⟩ = Σᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
def frobInner (A B : Matrix (Fin p) (Fin p) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- The expected squared Frobenius error of the convex combination `(1 - ρ) S₁ + ρ S₂` against
the true covariance `R`. -/
noncomputable def risk (P : Measure Ω) (S₁ S₂ : Ω → Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (ρ : ℝ) : ℝ :=
  ∫ ω, frobInner ((1 - ρ) • S₁ ω + ρ • S₂ ω - R) ((1 - ρ) • S₁ ω + ρ • S₂ ω - R) ∂P

/-- The optimal shrinkage intensity for two arbitrary estimates (no identity target):
`E⟨S₁ - R, S₁ - S₂⟩ / E‖S₁ - S₂‖²`, clipped to `[0, 1]`. -/
noncomputable def optimalRho (P : Measure Ω) (S₁ S₂ : Ω → Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  max 0 (min 1
    ((∫ ω, frobInner (S₁ ω - R) (S₁ ω - S₂ ω) ∂P) /
      ∫ ω, frobInner (S₁ ω - S₂ ω) (S₁ ω - S₂ ω) ∂P))

/-- The Ledoit–Wolf quadratic-mean optimality step holds for a convex combination of two
arbitrary square-integrable random matrices: whenever the two estimates differ with positive
expected squared Frobenius distance, `optimalRho` minimizes the risk over `ρ ∈ [0, 1]`. -/
theorem main (P : Measure Ω) [IsProbabilityMeasure P]
    (S₁ S₂ : Ω → Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (h₁ : ∀ i j, MemLp (fun ω => S₁ ω i j) 2 P)
    (h₂ : ∀ i j, MemLp (fun ω => S₂ ω i j) 2 P)
    (hD : 0 < ∫ ω, frobInner (S₁ ω - S₂ ω) (S₁ ω - S₂ ω) ∂P) :
    IsMinOn (risk P S₁ S₂ R) (Set.Icc 0 1) (optimalRho P S₁ S₂ R) := by
  sorry

end OMA.S_mo_114224
