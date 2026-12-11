import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Fintype.Perm

open MeasureTheory Module

namespace OMA.S_mo_486565

noncomputable def translate {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗ ℂ (g * ·) (measurePreserving_mul_left μ g)

noncomputable def characterVector {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (χ : G →* Circle) (hχ : Continuous χ) : Lp ℂ 2 μ :=
  (MemLp.of_le (memLp_const (1 : ℂ))
    (continuous_subtype_val.comp hχ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      change ‖(χ x : ℂ)‖ ≤ ‖(1 : ℂ)‖
      rw [Circle.norm_coe, norm_one])).toLp
    (fun x => (χ x : ℂ))

abbrev FiniteGroup := Equiv.Perm (Fin 3)

noncomputable def finiteTranslate (g : FiniteGroup) :
    (FiniteGroup → ℂ) →ₗ[ℂ] (FiniteGroup → ℂ) where
  toFun f x := f (g * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- Surajit, MathOverflow 486565, https://mathoverflow.net/questions/486565
The general question uses matrix coefficients in the Peter–Weyl basis sense.
For the counterexample, L² of the finite discrete group is identified with
the space of complex-valued functions. Every linear endomorphism there is
closed with compact resolvent for its absolute value and bounded commutators.
Failure in every linear basis also rules out unitary equivalence to the
proposed form. In the abelian case the irreducible coefficients are characters.
We use normalized Haar measure with measurable multiplication, as in the
countable character setting of the question. The proof uses only domain
inclusion and equivariance, so it also applies under the other hypotheses. -/
theorem main :
    (∃ D : (FiniteGroup → ℂ) →ₗ[ℂ] (FiniteGroup → ℂ),
      (∀ g f, D (finiteTranslate g f) = finiteTranslate g (D f)) ∧
      (∀ (ι : Type) (b : Basis ι ℂ (FiniteGroup → ℂ)),
        ¬ ∃ (scales : ι → ℂ) (ψ : ι → ι), ∀ i, D (b i) = scales i • b (ψ i))) ∧
    (∀ {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
      [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
      (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
      (E : Submodule ℂ (Lp ℂ 2 μ)) (D : E →ₗ[ℂ] Lp ℂ 2 μ)
      (hEquiv : ∀ (g : G) (f : E) (hf : translate μ g f.1 ∈ E),
        D ⟨translate μ g f.1, hf⟩ = translate μ g (D f))
      (χ : G →* Circle) (hχ : Continuous χ) (hDom : characterVector μ χ hχ ∈ E),
      ∃ c : ℂ, D ⟨characterVector μ χ hχ, hDom⟩ = c • characterVector μ χ hχ) := by
  sorry

end OMA.S_mo_486565
