/-
Problem: mo-323003 — Linear projection from a point preserves flatness
Source: https://mathoverflow.net/questions/323003

Let $\pi:\mathcal{X} \to S$ be a flat family of affine curves contained in $\mathbb{C}^n$
for $n \ge 3$ i.e., $\mathcal{X} \hookrightarrow \mathbb{C}^n_S$ and the inclusion commutes
with the natural morphism to $S$. Let $p \in \mathbb{C}^n$ be a general point (not intersecting
any $\mathcal{X}_s$) and $\phi:\mathbb{C}^n_S \backslash (p \times S) \to \mathbb{C}^{n-1}_S$
be the trivial deformation of the linear projection from the point $p$. Let
$\mathcal{Y} \subset \mathbb{C}^{n-1}_S$ be the image of $\mathcal{X}$ under the morphism $\phi$.
Is $\mathcal{Y}$ going to be $S$-flat (under the natural morphism to $S$)?
-/
import Mathlib

namespace OMA.S_mo_323003

/-- The fiber ideal of a closed subscheme `X ↪ 𝔸^n_{𝔸^m}` over a closed point `s : Fin m → ℂ`. -/
noncomputable def fiberIdeal (m n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) (MvPolynomial (Fin m) ℂ)))
    (s : Fin m → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  Ideal.map (MvPolynomial.map (MvPolynomial.eval s)) I

/-- A flat family of reduced affine curves embedded in `𝔸^n_S` over the smooth affine base
`S = 𝔸^m_ℂ = Spec ℂ[s_0, ..., s_{m-1}]`. -/
def IsFlatAffineCurveFamily (m n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) (MvPolynomial (Fin m) ℂ))) : Prop :=
  Module.Flat (MvPolynomial (Fin m) ℂ)
    (MvPolynomial (Fin n) (MvPolynomial (Fin m) ℂ) ⧸ I) ∧
  ∀ s : Fin m → ℂ,
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ fiberIdeal m n I s) = 1 ∧
    IsReduced (MvPolynomial (Fin n) ℂ ⧸ fiberIdeal m n I s)

/-- The point `p ∈ ℂ^n` does not lie on any closed fiber `X_s` (`s ∈ ℂ^m`). -/
def PointDisjointFromFibers (m n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) (MvPolynomial (Fin m) ℂ)))
    (p : Fin n → ℂ) : Prop :=
  ∀ s : Fin m → ℂ, ∃ f ∈ fiberIdeal m n I s, MvPolynomial.eval p f ≠ 0

/-- Pullback along the trivial deformation of the affine linear projection `ℂ^{n+1} → ℂ^n`
along the direction of `p` (with `p_n ≠ 0`), sending `x_i ↦ x_i - (p_i / p_n) x_n`. -/
noncomputable def linearProjHom (m n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ)))
    (p : Fin (n + 1) → ℂ) :
    MvPolynomial (Fin n) (MvPolynomial (Fin m) ℂ) →ₐ[MvPolynomial (Fin m) ℂ]
      (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ) ⧸ I) :=
  MvPolynomial.aeval fun i : Fin n =>
    Ideal.Quotient.mk I
      (MvPolynomial.X i.castSucc -
        MvPolynomial.C (MvPolynomial.C (p i.castSucc / p (Fin.last n))) *
          MvPolynomial.X (Fin.last n))

/-- Coordinate ring of the scheme-theoretic image under the linear projection `linearProjHom`. -/
noncomputable def linearProjImageRing (m n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ)))
    (p : Fin (n + 1) → ℂ) :
    Subalgebra (MvPolynomial (Fin m) ℂ)
      (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ) ⧸ I) :=
  (linearProjHom m n I p).range

/-- The denominator `x_n - p_n` in `𝒪(X)` for the affine chart `D_+(Z_n) ≅ 𝔸^n_S` of the
projective central projection from a finite point `p ∈ ℂ^{n+1}`. -/
noncomputable def centralProjDenom (m n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ)))
    (p : Fin (n + 1) → ℂ) :
    MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ) ⧸ I :=
  Ideal.Quotient.mk I
    (MvPolynomial.X (Fin.last n) - MvPolynomial.C (MvPolynomial.C (p (Fin.last n))))

/-- Pullback along the trivial deformation of the central/projective linear projection from
`p ∈ ℂ^{n+1}` on the standard affine chart `D_+(Z_n) ≅ 𝔸^n_S`, sending
`y_i ↦ (x_i - p_i) / (x_n - p_n)`. -/
noncomputable def centralProjHom (m n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ)))
    (p : Fin (n + 1) → ℂ) :
    MvPolynomial (Fin n) (MvPolynomial (Fin m) ℂ) →ₐ[MvPolynomial (Fin m) ℂ]
      Localization.Away (centralProjDenom m n I p) :=
  MvPolynomial.aeval fun i : Fin n =>
    Localization.mk
      (Ideal.Quotient.mk I
        (MvPolynomial.X i.castSucc - MvPolynomial.C (MvPolynomial.C (p i.castSucc))))
      ⟨centralProjDenom m n I p, Submonoid.mem_powers (centralProjDenom m n I p)⟩

/-- Coordinate ring of the affine chart `Y ∩ D_+(Z_n)` of the scheme-theoretic image under
central projection from `p ∈ ℂ^{n+1}`. -/
noncomputable def centralProjImageRing (m n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ)))
    (p : Fin (n + 1) → ℂ) :
    Subalgebra (MvPolynomial (Fin m) ℂ) (Localization.Away (centralProjDenom m n I p)) :=
  (centralProjHom m n I p).range

/-- Reading 1: Affine linear projection along a general direction `p` preserves `S`-flatness. -/
def LinearProjPreservesFlatness : Prop :=
  ∀ (m n : ℕ), 2 ≤ n →
    ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ))),
      IsFlatAffineCurveFamily m (n + 1) I →
      ∃ (P : MvPolynomial (Fin (n + 1)) ℂ), P ≠ 0 ∧
        ∀ (p : Fin (n + 1) → ℂ),
          MvPolynomial.eval p P ≠ 0 →
          p (Fin.last n) ≠ 0 →
          PointDisjointFromFibers m (n + 1) I p →
          Module.Flat (MvPolynomial (Fin m) ℂ) (linearProjImageRing m n I p)

/-- Reading 2: Central/projective projection from a general finite point `p ∈ ℂ^{n+1}`
(on the standard affine chart `D_+(Z_n) ≅ 𝔸^n_S`) preserves `S`-flatness. -/
def CentralProjPreservesFlatness : Prop :=
  ∀ (m n : ℕ), 2 ≤ n →
    ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℂ))),
      IsFlatAffineCurveFamily m (n + 1) I →
      ∃ (P : MvPolynomial (Fin (n + 1)) ℂ), P ≠ 0 ∧
        ∀ (p : Fin (n + 1) → ℂ),
          MvPolynomial.eval p P ≠ 0 →
          p (Fin.last n) ≠ 0 →
          PointDisjointFromFibers m (n + 1) I p →
          Module.Flat (MvPolynomial (Fin m) ℂ) (centralProjImageRing m n I p)

/-- MO 323003: Does linear projection from a general point `p ∈ ℂ^n` (`n ≥ 3`) preserve
`S`-flatness of a flat family of affine curves `X ↪ ℂ^n_S`? (Disproved under both the
affine linear projection and projective central projection interpretations.) -/
theorem main : LinearProjPreservesFlatness ∨ CentralProjPreservesFlatness := by sorry

end OMA.S_mo_323003
