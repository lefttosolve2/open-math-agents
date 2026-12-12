import OMAStatements.S_mo_212906

-- Reduction mo-212906.R1 of Is the compositum of all quadratic extensions of the rationals an ample field?
-- Credit: @para1lel

namespace OMA.R_mo_212906_R1

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_212906 (quadraticCompositum compositumToBase compositumPoints)

private theorem pointsOfAffine {A : Type} [CommRing A] [Algebra ℚ A] :
    Nonempty (compositumPoints (Spec (CommRingCat.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) ≃ (A →ₐ[ℚ] ↥quadraticCompositum)) := by
  let v := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
  let toHom (p : compositumPoints (Spec (CommRingCat.of A)) v) :
      A →ₐ[ℚ] ↥quadraticCompositum :=
    { (Spec.preimage p.1).hom with
      commutes' := fun q => by
        have hp := p.2
        rw [← Spec.map_preimage p.1, ← Spec.map_comp] at hp
        have hc := Spec.map_injective hp
        exact congrArg (fun f : CommRingCat.of ℚ ⟶ CommRingCat.of ↥quadraticCompositum => f q) hc }
  let toPoint (φ : A →ₐ[ℚ] ↥quadraticCompositum) :
      compositumPoints (Spec (CommRingCat.of A)) v :=
    ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
      change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ A)) = compositumToBase
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext φ.commutes)⟩
  refine ⟨⟨toHom, toPoint, ?_, ?_⟩⟩
  · intro p
    exact Subtype.ext (Spec.map_preimage p.1)
  · intro φ
    apply AlgHom.ext
    intro x
    change (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom x = φ x
    rw [Spec.preimage_map]
    rfl

/-- Northcott finiteness for the compositum of all quadratic extensions of ℚ,
the abelian case of Bombieri–Zannier, *A note on heights in certain infinite extensions of Q*. -/
def H1 : Prop :=
  ∀ B : ℝ, Set.Finite {x : ↥quadraticCompositum | NumberField.absMulHeight₁ x ≤ B}

/-- Find an affine witness whose points have bounded height on a fixed finite set of generators. -/
def H2 : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (s : Finset A) (B : ℝ),
    let v := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
    Algebra.adjoin ℚ (s : Set A) = ⊤ ∧ Smooth v ∧ GeometricallyIrreducible v ∧
      0 < topologicalKrullDim (Spec (CommRingCat.of A)) ∧
      Nonempty (A →ₐ[ℚ] ↥quadraticCompositum) ∧
      ∀ φ : A →ₐ[ℚ] ↥quadraticCompositum, ∀ a ∈ s, NumberField.absMulHeight₁ (φ a) ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_mo_212906.main := by
  intro hNorthcott hBounded
  obtain ⟨A, _, _, s, B, hs, hSmooth, hIrred, hDim, hNonempty, hBound⟩ := hBounded
  obtain ⟨e⟩ := pointsOfAffine (A := A)
  let _ : Fintype {x : ↥quadraticCompositum // NumberField.absMulHeight₁ x ≤ B} :=
    (hNorthcott B).fintype
  let coords (φ : A →ₐ[ℚ] ↥quadraticCompositum) :
      s → {x : ↥quadraticCompositum // NumberField.absMulHeight₁ x ≤ B} :=
    fun a => ⟨φ a, hBound φ a a.property⟩
  have hInj : Function.Injective coords := by
    intro φ ψ h
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    exact congrArg Subtype.val (congrFun h ⟨a, ha⟩)
  let v := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
  let _ : Smooth v := hSmooth
  exact ⟨Spec (CommRingCat.of A), v, inferInstance, inferInstance, inferInstance,
    hSmooth, hIrred, hDim, hNonempty.map e.symm, Finite.of_injective (coords ∘ e) (hInj.comp e.injective)⟩

end OMA.R_mo_212906_R1
