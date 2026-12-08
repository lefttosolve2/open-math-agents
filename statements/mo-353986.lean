import Mathlib

/-!
# Is the switch automorphism inner for continuous-trace $C^*$-algebras?

Source: https://mathoverflow.net/questions/353986

For any continuous-trace complex $C^*$-algebra `A` with hull-kernel spectrum `T` and any
balanced $C^*$-tensor product `B` of `A` with itself over `C_0(T)`, we formalize whether the
switch automorphism `a ⊗_T b ↦ b ⊗_T a` of `B` is inner — i.e., implemented by conjugation by
an invertible element `g` of the multiplier algebra `DoubleCentralizer ℂ B` (which canonically
identifies with `B` whenever `B` is unital) — and whether `g` can be chosen unitary.
-/

namespace OMA.S_mo_353986

universe u v

/-- A nonzero irreducible complex Hilbert-space `⋆`-representation of a `C⋆`-algebra `A`. -/
structure IrredRep (A : Type u) [NonUnitalCStarAlgebra A] where
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]
  hom : A →⋆ₙₐ[ℂ] (carrier →L[ℂ] carrier)
  exists_ne_zero : ∃ a : A, hom a ≠ 0
  isIrreducible :
    ∀ S : Submodule ℂ carrier, IsClosed (S : Set carrier) →
      (∀ a : A, ∀ x ∈ S, hom a x ∈ S) → S = ⊥ ∨ S = ⊤

instance instIrredRepNormed {A : Type u} [NonUnitalCStarAlgebra A] (π : IrredRep A) :
    NormedAddCommGroup π.carrier := π.normedAddCommGroup

instance instIrredRepInner {A : Type u} [NonUnitalCStarAlgebra A] (π : IrredRep A) :
    InnerProductSpace ℂ π.carrier := π.innerProductSpace

instance instIrredRepComplete {A : Type u} [NonUnitalCStarAlgebra A] (π : IrredRep A) :
    CompleteSpace π.carrier := π.completeSpace

/-- Unitary equivalence of irreducible `⋆`-representations of `A`. -/
def IrredEquiv {A : Type u} [NonUnitalCStarAlgebra A] (π₁ π₂ : IrredRep A) : Prop :=
  ∃ U : π₁.carrier ≃ₗᵢ[ℂ] π₂.carrier,
    ∀ (a : A) (x : π₁.carrier), U (π₁.hom a x) = π₂.hom a (U x)

/-- The unitary-equivalence setoid on irreducible `⋆`-representations of `A`. -/
def irredSetoid (A : Type u) [NonUnitalCStarAlgebra A] : Setoid (IrredRep A) where
  r := IrredEquiv
  iseqv :=
    ⟨fun π => ⟨LinearIsometryEquiv.refl ℂ π.carrier, fun _ _ => rfl⟩,
     fun ⟨U, hU⟩ => ⟨U.symm, fun a y =>
       U.injective ((U.apply_symm_apply _).trans
         ((congrArg _ (U.apply_symm_apply y)).symm.trans (hU a (U.symm y)).symm))⟩,
     fun ⟨U₁, h₁⟩ ⟨U₂, h₂⟩ => ⟨U₁.trans U₂, fun a x =>
       (congrArg U₂ (h₁ a x)).trans (h₂ a (U₁ x))⟩⟩

/-- The spectrum `T` of a `C⋆`-algebra `A`: unitary equivalence classes of irreducible
`⋆`-representations, endowed with the hull-kernel (Jacobson) topology. -/
def CStarSpectrum (A : Type u) [NonUnitalCStarAlgebra A] : Type (u + 1) :=
  Quotient (irredSetoid A)

/-- The primitive-ideal kernel associated with a point of `CStarSpectrum A`. -/
def primKer {A : Type u} [NonUnitalCStarAlgebra A] : CStarSpectrum A → Set A :=
  Quotient.lift (fun π => {a : A | π.hom a = 0})
    (fun _ _ ⟨U, hU⟩ => Set.ext fun a =>
      ⟨fun h => ContinuousLinearMap.ext fun y =>
        ((congrArg _ (U.apply_symm_apply y)).symm.trans (hU a (U.symm y)).symm).trans
          ((congrArg U (congrArg (fun T => T (U.symm y)) h)).trans (map_zero U)),
       fun h => ContinuousLinearMap.ext fun x =>
        U.injective ((hU a x).trans
          ((congrArg (fun T => T (U x)) h).trans (map_zero U).symm))⟩)

instance instTopologicalSpaceCStarSpectrum (A : Type u) [NonUnitalCStarAlgebra A] :
    TopologicalSpace (CStarSpectrum A) :=
  TopologicalSpace.generateFrom
    {V : Set (CStarSpectrum A) | ∃ a : A, V = {t : CStarSpectrum A | a ∉ primKer t}}

/-- The canonical `[0, ∞]`-valued trace of a positive bounded operator on a Hilbert space. -/
noncomputable def posOpTrace {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) : ENNReal :=
  ⨆ e : (n : ℕ) × {f : Fin n → H // Orthonormal ℂ f},
    ∑ i : Fin e.1, ENNReal.ofReal (RCLike.re (@inner ℂ H _ (e.2.1 i) (S (e.2.1 i))))

/-- The trace `t ↦ tr(π_t(a))` of `a : A` as a function on `CStarSpectrum A`. -/
noncomputable def repTrace {A : Type u} [NonUnitalCStarAlgebra A] (a : A) :
    CStarSpectrum A → ENNReal :=
  Quotient.lift (fun π => posOpTrace (π.hom a))
    (fun _ _ ⟨U, hU⟩ =>
      have step : ∀ {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
          [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
          (S₁ : H₁ →L[ℂ] H₁) (S₂ : H₂ →L[ℂ] H₂) (W : H₁ ≃ₗᵢ[ℂ] H₂),
          (∀ x : H₁, W (S₁ x) = S₂ (W x)) → posOpTrace S₁ ≤ posOpTrace S₂ :=
        fun S₁ _ W hW => iSup_le fun e => le_iSup_of_le
          ⟨e.1, ⟨W ∘ e.2.1, W.toLinearIsometry.orthonormal_comp_iff.mpr e.2.2⟩⟩
          (le_of_eq (Finset.sum_congr rfl fun i _ =>
            congrArg (fun z : ℂ => ENNReal.ofReal (RCLike.re z))
              ((W.inner_map_map (e.2.1 i) (S₁ (e.2.1 i))).symm.trans
                (congrArg _ (hW (e.2.1 i))))))
      le_antisymm (step _ _ U (hU a))
        (step _ _ U.symm fun y =>
          U.injective ((U.apply_symm_apply _).trans
            ((congrArg _ (U.apply_symm_apply y)).symm.trans (hU a (U.symm y)).symm))))

/-- The positive continuous-trace elements of `A` (Dixmier, C*-Algebras, 4.5.2): positive
elements `a = x⋆ * x` whose spectrum trace `t ↦ tr(π_t(a))` is finite and continuous. -/
def continuousTraceCone (A : Type u) [NonUnitalCStarAlgebra A] : Set A :=
  {a : A | (∃ x : A, a = star x * x) ∧
    ∃ g : C(CStarSpectrum A, ℝ),
      ∀ t : CStarSpectrum A, 0 ≤ g t ∧ repTrace a t = ENNReal.ofReal (g t)}

/-- A `C⋆`-algebra `A` has continuous trace if the linear span of `continuousTraceCone A`
is dense in `A` (Dixmier, C*-Algebras, Definition 4.5.2). -/
def IsContinuousTrace (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  Dense ((Submodule.span ℂ (continuousTraceCone A) : Submodule ℂ A) : Set A)

/-- The Dauns-Hofmann `C_0(T)`-action relation `π_t(fa) = f(t) • π_t(a)` for all `t ∈ T`. -/
def IsSpectrumSMul {A : Type u} [NonUnitalCStarAlgebra A]
    (f : ZeroAtInftyContinuousMap (CStarSpectrum A) ℂ) (a fa : A) : Prop :=
  ∀ π : IrredRep A, π.hom fa = f (Quotient.mk (irredSetoid A) π) • π.hom a

/-- A balanced `C⋆`-tensor product `B = A ⊗_T A` over `C_0(T)` equipped with its switch
`⋆`-automorphism `a ⊗_T b ↦ b ⊗_T a`. -/
structure BalancedTensorWithSwitch (A : Type u) [NonUnitalCStarAlgebra A]
    (B : Type v) [NonUnitalCStarAlgebra B] where
  tns : A →ₗ[ℂ] A →ₗ[ℂ] B
  tns_mul : ∀ a₁ a₂ b₁ b₂ : A, tns (a₁ * a₂) (b₁ * b₂) = tns a₁ b₁ * tns a₂ b₂
  tns_star : ∀ a b : A, star (tns a b) = tns (star a) (star b)
  tns_balanced : ∀ (f : ZeroAtInftyContinuousMap (CStarSpectrum A) ℂ) (a fa b fb : A),
    IsSpectrumSMul f a fa → IsSpectrumSMul f b fb → tns fa b = tns a fb
  dense_span : Dense ((Submodule.span ℂ {x : B | ∃ a b : A, tns a b = x} : Submodule ℂ B) : Set B)
  switchAut : B ≃⋆ₐ[ℂ] B
  switchAut_tns : ∀ a b : A, switchAut (tns a b) = tns b a

/-- The switch automorphism of `A ⊗_T A` is inner for every continuous-trace `C⋆`-algebra `A`,
and the implementing invertible multiplier can be chosen unitary. -/
theorem main :
    ∀ (A : Type u) [NonUnitalCStarAlgebra A], IsContinuousTrace A →
      ∀ (B : Type v) [NonUnitalCStarAlgebra B] (P : BalancedTensorWithSwitch A B),
        (∃ g : (DoubleCentralizer ℂ B)ˣ, ∀ x : B,
          (g : DoubleCentralizer ℂ B) * DoubleCentralizer.coe ℂ x *
            (↑g⁻¹ : DoubleCentralizer ℂ B) = DoubleCentralizer.coe ℂ (P.switchAut x)) ∧
        (∃ u : unitary (DoubleCentralizer ℂ B), ∀ x : B,
          (u : DoubleCentralizer ℂ B) * DoubleCentralizer.coe ℂ x *
            star (u : DoubleCentralizer ℂ B) = DoubleCentralizer.coe ℂ (P.switchAut x)) := by
  sorry

end OMA.S_mo_353986
