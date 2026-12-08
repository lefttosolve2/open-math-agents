import Mathlib

/-!
# Which RKHSs can be embedded in a local Sobolev space?

Source: https://mathoverflow.net/questions/501386
Credit: @bufoproover

Let X be an open subset of ℝⁿ, and let Fₖ be the real reproducing kernel Hilbert
space on X with kernel k. For a given real β > 0, which kernels give
Fₖ ⊆ W_loc^{β,2}(X)? The source asks whether the proposed equivalence (1)
holds: for every β > 0, Fₖ ⊆ W_loc^{β,2}(X) if and only if
k ∈ W_loc^{β,2}(X × X).

The dimension n ranges over the natural numbers, with coordinates indexed by
`Fin n`. The product has joint Euclidean coordinates indexed by
`Fin n ⊕ Fin n`, with the left and right summands indexing the first and second
factors, respectively. We quantify over real reproducing kernel Hilbert spaces
and use their scalar reproducing kernels, with no continuity or strict
positive-definiteness assumption on the kernels.

Local Sobolev membership means that on each positive-radius ball whose closed
ball lies in the domain, the function agrees Lebesgue-almost everywhere with
a whole-space Sobolev function of order β and exponent 2. We use the L² Bessel
potential convention for whole-space membership, including nonintegral β.
Real values are viewed as complex values for this definition. The inclusion
in (1) means local Sobolev membership for every pointwise RKHS function; it
does not separately require injectivity of passage to almost-everywhere classes.
-/

namespace OMA.S_mo_501386

open MeasureTheory

def MemWholeSobolevTwo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (β : ℝ) (g : Lp ℂ 2 (volume : Measure E)) : Prop := by
  first
  | exact (g.toTemperedDistribution : TemperedDistribution E ℂ).MemSobolev β 2
  | exact Integrable (fun ξ : E =>
      Real.rpow (1 + ‖ξ‖ ^ (2 : ℕ)) β *
        ‖(Lp.fourierTransformₗᵢ E ℂ g) ξ‖ ^ (2 : ℕ)) volume

def MemLocalSobolevTwo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (U : Set E) (β : ℝ) (f : U → ℝ) : Prop :=
  ∀ (a : E) (r : ℝ), 0 < r → Metric.closedBall a r ⊆ U →
    ∃ g : Lp ℂ 2 (volume : Measure E), MemWholeSobolevTwo β g ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball a r)),
        ∀ hx : x ∈ U, g x = Complex.ofReal (f ⟨x, hx⟩)

def splitCoordinates {n : ℕ} (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 (fun i => z.ofLp (Sum.inl i)),
   WithLp.toLp 2 (fun i => z.ofLp (Sum.inr i)))

abbrev productDomain {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  {z | (splitCoordinates z).1 ∈ X ∧ (splitCoordinates z).2 ∈ X}

noncomputable def scalarKernel {S : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H S ℝ]
    (x y : S) : ℝ := by
  let K : S → S → (ℝ →L[ℝ] ℝ) := by
    first
    | exact RKHS.kernel ℝ H
    | exact RKHS.kernel ℝ H S ℝ
    | exact RKHS.kernel H
    | exact RKHS.kernel (𝕜 := ℝ) (H := H)
    | exact RKHS.kernel (𝕜 := ℝ) (E := H)
  exact K x y 1

theorem main :
    ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (_hX : IsOpen X)
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H X ℝ] (β : ℝ) (_hβ : 0 < β),
      (∀ f : H, MemLocalSobolevTwo X β (fun x => f x)) ↔
        MemLocalSobolevTwo (productDomain X) β (fun z =>
          scalarKernel H ⟨(splitCoordinates z.val).1, z.property.1⟩
            ⟨(splitCoordinates z.val).2, z.property.2⟩) := by
  sorry

end OMA.S_mo_501386
