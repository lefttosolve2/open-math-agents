import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Neron defect of smoothness for centralizer group schemes over `ℂ⟦t⟧`

Let `G` be a semisimple simply connected algebraic group over `ℂ` (specialized here to `G = SL_n`
with `n ≥ 2`) and let `γ ∈ G(ℂ⟦t⟧)` be an element whose generic fiber in `G(ℂ((t)))` is regular
semisimple. Let `I_γ` be the scheme-theoretic centralizer group scheme of `γ` over `ℂ⟦t⟧`, and let
`e` be its canonical identity section. The Neron defect of smoothness of `I_γ` along `e` is the
`ℂ⟦t⟧`-module length of the torsion submodule of the pulled-back module of relative Kaehler
differentials `e* Ω¹_{I_γ / ℂ⟦t⟧}`. This file formalizes the question of whether this Neron defect
of smoothness is determined by the Weyl discriminant of `γ`.

Source: https://mathoverflow.net/questions/141951
-/

namespace OMA.S_mo_141951

/-- The discrete valuation ring `R = ℂ⟦t⟧` of complex formal power series. -/
abbrev BaseRing : Type :=
  PowerSeries ℂ

/-- The fraction field `K = Frac(ℂ⟦t⟧) ≅ ℂ((t))` of complex formal Laurent series. -/
abbrev GenericField : Type :=
  FractionRing BaseRing

/-- The matrix `(X_{i,j})` of polynomial coordinate functions on `Mat_n` over `ℂ⟦t⟧`. -/
noncomputable def genericMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) BaseRing) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The `(i, j)`-entry of the commutation matrix `X γ - γ X` in `ℂ⟦t⟧[X_{a,b}]`. -/
noncomputable def commutatorPoly {n : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing) (i j : Fin n) :
    MvPolynomial (Fin n × Fin n) BaseRing :=
  let C' : BaseRing →+* MvPolynomial (Fin n × Fin n) BaseRing := MvPolynomial.C
  let γP : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) BaseRing) := γ.1.map C'
  (genericMatrix n * γP - γP * genericMatrix n) i j

/-- The defining ideal of the scheme-theoretic centralizer `I_γ = Z_{SL_n}(γ)` over `ℂ⟦t⟧`, cut
out inside `Mat_{n, ℂ⟦t⟧}` by `det(X) = 1` and the commutation relations `X γ = γ X`. -/
noncomputable def centralizerIdeal (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing) :
    Ideal (MvPolynomial (Fin n × Fin n) BaseRing) :=
  Ideal.span
    ({(genericMatrix n).det - 1} ∪ Set.range fun p : Fin n × Fin n => commutatorPoly γ p.1 p.2)

/-- The coordinate `ℂ⟦t⟧`-algebra `𝒪(I_γ)` of the centralizer group scheme `I_γ ⊆ SL_{n, ℂ⟦t⟧}`. -/
abbrev CentralizerAlgebra (n : ℕ)
    (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing) : Type :=
  MvPolynomial (Fin n × Fin n) BaseRing ⧸ centralizerIdeal n γ

/-- Predicate specifying the canonical identity section `e : Spec(ℂ⟦t⟧) → I_γ` via its
augmentation `ε : 𝒪(I_γ) →ₐ[ℂ⟦t⟧] ℂ⟦t⟧` sending each matrix entry `X_{i,j}` to `δ_{i,j}`. -/
def IsIdentitySection {n : ℕ} {γ : Matrix.SpecialLinearGroup (Fin n) BaseRing}
    (ε : CentralizerAlgebra n γ →ₐ[BaseRing] BaseRing) : Prop :=
  ∀ i j : Fin n,
    ε (Ideal.Quotient.mk (centralizerIdeal n γ) (MvPolynomial.X (i, j))) =
      (1 : Matrix (Fin n) (Fin n) BaseRing) i j

/-- The Neron defect of smoothness of an affine `R`-scheme `Spec(B)` along a section
`ε : B →ₐ[R] R`, defined as the `R`-module length of the torsion submodule of the pulled-back
module of relative Kaehler differentials `e* Ω¹_{B/R} = Ω¹_{B/R} ⊗_B R`. -/
noncomputable def pullbackDefect {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (ε : B →ₐ[R] R) : ℕ∞ :=
  letI : Module B R := Module.compHom R ε.toRingHom
  Module.length R (Submodule.torsion R (TensorProduct B (KaehlerDifferential R B) R))

/-- The Neron defect of smoothness of `I_γ` along its identity section `e`, namely the
`ℂ⟦t⟧`-module length of the torsion submodule of `e* Ω¹_{I_γ / ℂ⟦t⟧}`. -/
noncomputable def neronDefect {n : ℕ} {γ : Matrix.SpecialLinearGroup (Fin n) BaseRing}
    (ε : CentralizerAlgebra n γ →ₐ[BaseRing] BaseRing) : ℕ∞ :=
  @pullbackDefect BaseRing (CentralizerAlgebra n γ) _ _ _ ε

/-- An element `γ ∈ SL_n(ℂ⟦t⟧)` is regular semisimple on the generic fiber `SL_n(ℂ((t)))` if its
characteristic polynomial over `Frac(ℂ⟦t⟧) ≅ ℂ((t))` is separable. -/
def IsGenericRegularSemisimple {n : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing) : Prop :=
  ((γ.1.map (algebraMap BaseRing GenericField)).charpoly).Separable

/-- The Weyl discriminant `D_{SL_n}(γ) = ∏_{i ≠ j} (1 - λ_i / λ_j) = (-1)^{n(n-1)/2} disc(χ_γ)`
in `ℂ⟦t⟧` of an element `γ ∈ SL_n(ℂ⟦t⟧)`. -/
noncomputable def weylDiscriminant {n : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing) : BaseRing :=
  (-1 : BaseRing) ^ (n * (n - 1) / 2) * Polynomial.discr γ.1.charpoly

/-- For every `n ≥ 2` (so `G = SL_n` is semisimple and simply connected over `ℂ`), is the Neron
defect of smoothness of the centralizer group scheme `I_γ` along its identity section determined
as a function of the Weyl discriminant of `γ` for all generically regular semisimple
`γ ∈ SL_n(ℂ⟦t⟧)`? -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ F : BaseRing → ℕ∞,
        ∀ (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing)
          (ε : CentralizerAlgebra n γ →ₐ[BaseRing] BaseRing),
          IsGenericRegularSemisimple γ →
          IsIdentitySection ε →
          neronDefect ε = F (weylDiscriminant γ) := by
  sorry

end OMA.S_mo_141951
