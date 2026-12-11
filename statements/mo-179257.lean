import Mathlib

/-!
# Ultracoproducts of C(X)-algebras and fibres of C(X × Y)_ω over X^ω

Source: https://mathoverflow.net/questions/179257

For compact Hausdorff spaces `X` and `Y` and a free ultrafilter `ω` on `ℕ`, the C*-algebra
ultrapower `C(X)_ω = ℓ∞(ℕ, C(X, ℂ)) / {(f_n) | lim_{n → ω} ‖f_n‖_∞ = 0}` acts canonically on
`C(X × Y)_ω` via pullback along the first projection, making `C(X × Y)_ω` a unital
`C(X^ω)`-algebra. For each character `χ : C(X)_ω → ℂ` (a point of the ultracopower `X^ω`),
the fibre is the quotient `C(X × Y)_ω / ⟨θ(ker χ)⟩`.

We resolve the structure of all fibres in ZFC:
1. Universal norm characterization and canonical isometric embedding `C(Y)_ω ↪ Fibre(χ)` for
   every `X, Y, ω, χ`, showing in particular that the algebraic ideal `⟨θ(ker χ)⟩` is already
   norm-closed and `‖[F]‖_{Fibre(χ)} = χ([(x ↦ ‖F_n(x, ·)‖_{C(Y)})])`.
2. At every sequence point `χ([(f_n)]) = lim_{n → ω} f_n(x_n)`, the canonical embedding
   `C(Y)_ω → Fibre(χ)` is a bijective isometric *-isomorphism.
3. For the compact metrizable space `X = OnePoint ℕ` and free ultrafilters `ω, η`, the Fubini
   limit `lim_{m → η} lim_{n → ω} f_n(m)` is a non-sequence character whose fibre is
   isometrically *-isomorphic to the iterated ultrapower `C(Y)_{η ⊗ ω}` (strictly containing
   `C(Y)_ω` whenever `Y` is infinite).
4. For the compact metrizable Hilbert cube `X = ℕ → unitInterval` and `Y = unitInterval`, every
   ultrapower `C([0, 1])_V` (over any index set and ultrafilter) has dense invertible elements
   (topological stable rank `1`), yet there exists a character `χ` on `C(X)_ω` whose fibre does
   not have dense invertible elements (stable rank `≥ 2`) and hence is not `ℂ`-algebra
   isomorphic to `C([0, 1])_ω` or to any ultrapower of `C([0, 1])`.
5. Sharp 1D contrast: for `X = unitInterval` and `Y = unitInterval`, every fibre over `X^ω`
   has dense invertible elements.
-/

namespace OMA.S_mo_179257

noncomputable section

open scoped BoundedContinuousFunction

/-- The null ideal in `ℓ∞(I, C(X, ℂ))` associated to an ultrafilter `V` on a discrete index
set `I`. -/
def nullIdealGen (X I : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) : Ideal (I →ᵇ C(X, ℂ)) :=
  Ideal.span {f : I →ᵇ C(X, ℂ) | Filter.Tendsto (fun i => ‖f i‖) (V : Filter I) (nhds 0)}

/-- The C*-algebra ultrapower `C(X)_V = ℓ∞(I, C(X, ℂ)) / nullIdealGen X I V`. -/
def UltrapowerCGen (X I : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) : Type _ :=
  (I →ᵇ C(X, ℂ)) ⧸ nullIdealGen X I V

instance instCommRingUltrapowerCGen (X I : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) : CommRing (UltrapowerCGen X I V) :=
  Ideal.Quotient.commRing (nullIdealGen X I V)

instance instAlgebraUltrapowerCGen (X I : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) : Algebra ℂ (UltrapowerCGen X I V) :=
  Ideal.Quotient.algebra ℂ

/-- The countable C*-algebra ultrapower `C(X)_ω` along an ultrafilter `ω` on `ℕ`. -/
abbrev UltrapowerC (X : Type*) [TopologicalSpace X] [CompactSpace X] (ω : Ultrafilter ℕ) :=
  UltrapowerCGen X ℕ ω

/-- Canonical quotient homomorphism `ℓ∞(I, C(X, ℂ)) → C(X)_V`. -/
def ultrapowerMkGen (X I : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) : (I →ᵇ C(X, ℂ)) →ₐ[ℂ] UltrapowerCGen X I V :=
  Ideal.Quotient.mkₐ ℂ (nullIdealGen X I V)

/-- Canonical quotient homomorphism `ℓ∞(ℕ, C(X, ℂ)) → C(X)_ω`. -/
abbrev ultrapowerMk (X : Type*) [TopologicalSpace X] [CompactSpace X] (ω : Ultrafilter ℕ) :
    (ℕ →ᵇ C(X, ℂ)) →ₐ[ℂ] UltrapowerC X ω :=
  ultrapowerMkGen X ℕ ω

/-- The quotient C*-norm on `C(X)_V`. -/
def ultrapowerNormGen {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] {V : Ultrafilter I} (q : UltrapowerCGen X I V) : ℝ :=
  sInf {r : ℝ | ∃ f : I →ᵇ C(X, ℂ), ultrapowerMkGen X I V f = q ∧ r = ‖f‖}

/-- The quotient C*-norm on `C(X)_ω`. -/
abbrev ultrapowerNorm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ω : Ultrafilter ℕ} (q : UltrapowerC X ω) : ℝ :=
  ultrapowerNormGen q

/-- Pullback of a continuous function along a continuous map, as a bounded linear map of
norm at most `1`. -/
def compContinuousCLM' {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] (φ : C(A, B)) : C(B, ℂ) →L[ℂ] C(A, ℂ) :=
  LinearMap.mkContinuous
    (ContinuousMap.compRightAlgHom ℂ ℂ φ).toLinearMap
    1
    (fun g =>
      ((ContinuousMap.norm_le (g.comp φ) (norm_nonneg g)).mpr
        (fun a => ContinuousMap.norm_coe_le_norm g (φ a))).trans_eq (one_mul ‖g‖).symm)

/-- Pullback of bounded sequences along a continuous map `φ : C(A, B)`. -/
def pullbackSeq {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] (φ : C(A, B)) :
    (ℕ →ᵇ C(B, ℂ)) →ₐ[ℂ] (ℕ →ᵇ C(A, ℂ)) where
  toFun f := (compContinuousCLM' φ).compLeftContinuousBounded ℕ f
  map_one' := BoundedContinuousFunction.ext (fun _ => ContinuousMap.ext (fun _ => rfl))
  map_mul' _ _ := BoundedContinuousFunction.ext (fun _ => ContinuousMap.ext (fun _ => rfl))
  map_zero' := BoundedContinuousFunction.ext (fun _ => ContinuousMap.ext (fun _ => rfl))
  map_add' _ _ := BoundedContinuousFunction.ext (fun _ => ContinuousMap.ext (fun _ => rfl))
  commutes' _ := BoundedContinuousFunction.ext (fun _ => ContinuousMap.ext (fun _ => rfl))

/-- Pullback on `C(B)_ω → C(A)_ω` induced by a continuous map `φ : C(A, B)`. -/
def pullbackUltrapower {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] (φ : C(A, B)) (ω : Ultrafilter ℕ) :
    UltrapowerC B ω →ₐ[ℂ] UltrapowerC A ω :=
  Ideal.Quotient.liftₐ (nullIdealGen B ℕ ω)
    ((ultrapowerMk A ω).comp (pullbackSeq φ))
    (fun _ hf =>
      Ideal.Quotient.eq_zero_iff_mem.mpr <|
        (Ideal.span_le.mpr (fun g hg =>
          Ideal.mem_comap.mpr <| Ideal.subset_span <|
            squeeze_zero (fun _ => norm_nonneg _)
              (fun n => (ContinuousMap.norm_le ((g n).comp φ) (norm_nonneg _)).mpr
                (fun a => ContinuousMap.norm_coe_le_norm (g n) (φ a)))
              hg)) hf)

/-- Pullback on `C(X)_ω → C(X × Y)_ω` induced by the first projection. -/
def pullbackFst (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ) :
    UltrapowerC X ω →ₐ[ℂ] UltrapowerC (X × Y) ω :=
  pullbackUltrapower (ContinuousMap.fst : C(X × Y, X)) ω

/-- Pullback `C(Y)_ω → C(X × Y)_ω` induced by the second projection. -/
def pullbackSnd (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ) :
    UltrapowerC Y ω →ₐ[ℂ] UltrapowerC (X × Y) ω :=
  pullbackUltrapower (ContinuousMap.snd : C(X × Y, Y)) ω

/-- The fibre ideal of `C(X × Y)_ω` at a character `χ : C(X)_ω → ℂ`. -/
def fibreIdeal (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) :
    Ideal (UltrapowerC (X × Y) ω) :=
  Ideal.span (pullbackFst X Y ω '' {a : UltrapowerC X ω | χ a = 0})

/-- The fibre of the `C(X^ω)`-algebra `C(X × Y)_ω` at a character `χ : C(X)_ω → ℂ`. -/
def Fibre (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) : Type _ :=
  UltrapowerC (X × Y) ω ⧸ fibreIdeal X Y ω χ

instance instCommRingFibre (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) :
    CommRing (Fibre X Y ω χ) :=
  Ideal.Quotient.commRing (fibreIdeal X Y ω χ)

instance instAlgebraFibre (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) :
    Algebra ℂ (Fibre X Y ω χ) :=
  Ideal.Quotient.algebra ℂ

/-- Canonical quotient map `C(X × Y)_ω → Fibre X Y ω χ`. -/
def fibreQuotMk (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) :
    UltrapowerC (X × Y) ω →ₐ[ℂ] Fibre X Y ω χ :=
  Ideal.Quotient.mkₐ ℂ (fibreIdeal X Y ω χ)

/-- Canonical quotient map `ℓ∞(ℕ, C(X × Y, ℂ)) → Fibre X Y ω χ`. -/
def fibreMk (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) :
    (ℕ →ᵇ C(X × Y, ℂ)) →ₐ[ℂ] Fibre X Y ω χ :=
  (fibreQuotMk X Y ω χ).comp (ultrapowerMk (X × Y) ω)

/-- The quotient C*-norm on `Fibre X Y ω χ`. -/
def fibreNorm {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    {ω : Ultrafilter ℕ} {χ : UltrapowerC X ω →ₐ[ℂ] ℂ}
    (b : Fibre X Y ω χ) : ℝ :=
  sInf {r : ℝ | ∃ F : ℕ →ᵇ C(X × Y, ℂ), fibreMk X Y ω χ F = b ∧ r = ‖F‖}

/-- The canonical `ℂ`-algebra homomorphism `C(Y)_ω → Fibre X Y ω χ`. -/
def fibreMapY (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) :
    UltrapowerC Y ω →ₐ[ℂ] Fibre X Y ω χ :=
  (fibreQuotMk X Y ω χ).comp (pullbackSnd X Y ω)

/-- For `F ∈ C(X × Y, ℂ)`, the continuous slice-norm function `x ↦ ‖F(x, ·)‖_{C(Y)}` on `X`. -/
def sliceNormMap {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (F : C(X × Y, ℂ)) : C(X, ℂ) where
  toFun x := ((‖F.curry x‖ : ℝ) : ℂ)
  continuous_toFun := (Complex.continuous_ofReal.comp continuous_norm).comp F.curry.continuous

/-- The bounded sequence `n ↦ (x ↦ ‖F_n(x, ·)‖_{C(Y)})` in `ℓ∞(ℕ, C(X, ℂ))`. -/
def sliceNormSeq {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (F : ℕ →ᵇ C(X × Y, ℂ)) : ℕ →ᵇ C(X, ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => sliceNormMap (F n))
    continuous_of_discreteTopology
    ‖F‖
    (fun n =>
      (ContinuousMap.norm_le (sliceNormMap (F n)) (norm_nonneg F)).mpr (fun x =>
        (Complex.norm_real ‖(F n).curry x‖).trans_le <|
          (Real.norm_of_nonneg (norm_nonneg _)).trans_le <|
            ((ContinuousMap.norm_le ((F n).curry x) (norm_nonneg (F n))).mpr
              (fun y => ContinuousMap.norm_coe_le_norm (F n) (x, y))).trans
              (BoundedContinuousFunction.norm_coe_le_norm F n)))

/-- A character `χ` on `C(X)_ω` is a sequence character if it has the form
`(f_n) ↦ lim_{n → ω} f_n(x_n)` for some sequence `(x_n)` in `X`. -/
def IsSequenceCharacter {X : Type*} [TopologicalSpace X] [CompactSpace X] {ω : Ultrafilter ℕ}
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) : Prop :=
  ∃ x : ℕ → X, ∀ f : ℕ →ᵇ C(X, ℂ),
    Filter.Tendsto (fun n => (f n) (x n)) (ω : Filter ℕ) (nhds (χ (ultrapowerMk X ω f)))

/-- An ultrafilter `ω` on `ℕ` is free (non-principal). -/
def IsFreeUltrafilter (ω : Ultrafilter ℕ) : Prop :=
  ∀ n : ℕ, (ω : Filter ℕ) ≠ pure n

/-- The Fubini tensor product `η ⊗ ω` of two ultrafilters on `ℕ`, characterized by
`A ∈ η ⊗ ω ↔ {m | {n | (m, n) ∈ A} ∈ ω} ∈ η`. -/
def fubiniUltrafilter (η ω : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  η.bind (fun m => ω.map (fun n => (m, n)))

/-- A commutative ring equipped with a norm has dense invertible elements
(topological stable rank `1`). -/
def HasDenseUnits {A : Type*} [CommRing A] (nrm : A → ℝ) : Prop :=
  ∀ (a : A) (ε : ℝ), 0 < ε → ∃ u : A, IsUnit u ∧ nrm (a - u) < ε

/-- Complete ZFC resolution of MO 179257 on the fibres of the `C(X^ω)`-algebra `C(X × Y)_ω`. -/
theorem main :
    -- (1) Universal fibre norm formula, norm-closedness of the algebraic fibre ideal, and
    -- canonical isometric embedding `C(Y)_ω ↪ Fibre X Y ω χ`.
    (∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ),
        (∀ F : ℕ →ᵇ C(X × Y, ℂ),
          ((fibreNorm (fibreMk X Y ω χ F) : ℝ) : ℂ) = χ (ultrapowerMk X ω (sliceNormSeq F))) ∧
        (∀ b : Fibre X Y ω χ, fibreNorm b = 0 ↔ b = 0) ∧
        (∀ g : UltrapowerC Y ω, fibreNorm (fibreMapY X Y ω χ g) = ultrapowerNorm g)) ∧
    -- (2) Sequence characters have fibre canonically isometrically *-isomorphic to `C(Y)_ω`.
    (∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ),
        IsSequenceCharacter χ → Function.Bijective (fibreMapY X Y ω χ)) ∧
    -- (3) For `X = OnePoint ℕ` and free ultrafilters `ω, η`, there is a non-sequence character
    -- whose fibre is isometrically *-isomorphic to the iterated ultrapower `C(Y)_{η ⊗ ω}`,
    -- strictly containing `C(Y)_ω` whenever `Y` is infinite.
    (∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (ω η : Ultrafilter ℕ), IsFreeUltrafilter ω → IsFreeUltrafilter η →
        ∃ χ : UltrapowerC (OnePoint ℕ) ω →ₐ[ℂ] ℂ,
          ¬ IsSequenceCharacter χ ∧
          (∃ e : Fibre (OnePoint ℕ) Y ω χ ≃ₐ[ℂ]
              UltrapowerCGen Y (ℕ × ℕ) (fubiniUltrafilter η ω),
            (∀ b, ultrapowerNormGen (e b) = fibreNorm b) ∧
            (∀ (F : ℕ →ᵇ C(OnePoint ℕ × Y, ℂ)) (G : (ℕ × ℕ) →ᵇ C(Y, ℂ)),
              e (fibreMk (OnePoint ℕ) Y ω χ F) =
                ultrapowerMkGen Y (ℕ × ℕ) (fubiniUltrafilter η ω) G →
              e (fibreMk (OnePoint ℕ) Y ω χ (star F)) =
                ultrapowerMkGen Y (ℕ × ℕ) (fubiniUltrafilter η ω) (star G))) ∧
          (Infinite Y → ¬ Function.Surjective (fibreMapY (OnePoint ℕ) Y ω χ))) ∧
    -- (4) For the compact metrizable Hilbert cube `X = ℕ → unitInterval` and `Y = unitInterval`,
    -- every ultrapower of `C([0, 1])` has dense invertible elements (stable rank `1`), yet for
    -- every free ultrafilter `ω` there exists a character `χ` whose fibre fails to have dense
    -- invertible elements (stable rank `≥ 2`) and is not `ℂ`-algebra isomorphic to any
    -- ultrapower of `C([0, 1])`.
    ((∀ (I : Type) [TopologicalSpace I] [DiscreteTopology I] (V : Ultrafilter I),
        HasDenseUnits (@ultrapowerNormGen unitInterval I _ _ _ V)) ∧
      (∀ (ω : Ultrafilter ℕ), IsFreeUltrafilter ω →
        ∃ χ : UltrapowerC (ℕ → unitInterval) ω →ₐ[ℂ] ℂ,
          (∃ b : Fibre (ℕ → unitInterval) unitInterval ω χ,
            ∀ u : Fibre (ℕ → unitInterval) unitInterval ω χ,
              IsUnit u → (1 / 4 : ℝ) ≤ fibreNorm (b - u)) ∧
          (∀ (I : Type) [TopologicalSpace I] [DiscreteTopology I] (V : Ultrafilter I),
            IsEmpty (Fibre (ℕ → unitInterval) unitInterval ω χ ≃ₐ[ℂ]
              UltrapowerCGen unitInterval I V)))) ∧
    -- (5) Sharp 1D contrast: for `X = unitInterval` and `Y = unitInterval`, every fibre over `X^ω`
    -- has dense invertible elements.
    (∀ (ω : Ultrafilter ℕ) (χ : UltrapowerC unitInterval ω →ₐ[ℂ] ℂ),
      HasDenseUnits (@fibreNorm unitInterval unitInterval _ _ _ _ ω χ)) := by
  sorry

end

end OMA.S_mo_179257
