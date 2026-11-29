import OMAStatements.S_mo_309673
import Mathlib

open OMA.S_mo_309673
open AlgebraicGeometry CategoryTheory

/-!
Proof (it does not use the Noetherian or locally factorial hypotheses). Suppose `𝒪_y ⊆ 𝒪_x`
inside `K(X)`. The inclusion is a ring map `φ : 𝒪_y → 𝒪_x`, so `Spec 𝒪_x → Spec 𝒪_y → X` and the
canonical `Spec 𝒪_x → X` are two maps from a reduced scheme to a separated one that agree after
the dominant map `Spec K(X) → Spec 𝒪_x`; hence they are equal. The closed point of `Spec 𝒪_x` goes
to `x` under the second map and to a generization of `y` under the first, so `x ⤳ y`, i.e.
`y ∈ closure {x}`.
-/

universe u

namespace OMA.Sol309673

lemma key (X : Scheme.{u}) [IsIntegral X] [X.IsSeparated] (x y : X)
    (hsub : Set.range (algebraMap (X.presheaf.stalk y) X.functionField) ⊆
          Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) : x ⤳ y := by
  set fx := algebraMap (X.presheaf.stalk x) X.functionField with hfx
  set fy := algebraMap (X.presheaf.stalk y) X.functionField with hfy
  have hinj : Function.Injective fx := IsFractionRing.injective _ _
  have hle : fy.range ≤ fx.range := fun a ha => hsub ha
  let e : X.presheaf.stalk x ≃+* fx.range :=
    RingEquiv.ofBijective fx.rangeRestrict ⟨fun a b h => hinj (congrArg Subtype.val h),
      fx.rangeRestrict_surjective⟩
  let φ : X.presheaf.stalk y →+* X.presheaf.stalk x :=
    e.symm.toRingHom.comp ((Subring.inclusion hle).comp fy.rangeRestrict)
  have hφ : fx.comp φ = fy := by
    ext a
    have : e (φ a) = Subring.inclusion hle (fy.rangeRestrict a) := by
      simp [φ]
    exact congrArg Subtype.val this
  let ψ : X.presheaf.stalk y ⟶ X.presheaf.stalk x := CommRingCat.ofHom φ
  let ι : Spec X.functionField ⟶ Spec (X.presheaf.stalk x) :=
    Spec.map (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial))
  have : IsDominant ι := by
    constructor
    change DenseRange (PrimeSpectrum.comap fx)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro a ha
    have : a = 0 := hinj (by simpa using ha)
    simp [this]
  have hfg : Spec.map ψ ≫ X.fromSpecStalk y = X.fromSpecStalk x := by
    apply ext_of_isDominant ι
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
    have : ψ ≫ X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) =
        X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) := by
      ext a
      exact congrArg (fun h : X.presheaf.stalk y →+* X.functionField => h a) hφ
    rw [this, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hx : X.fromSpecStalk x (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x :=
    Scheme.fromSpecStalk_closedPoint
  rw [← hfg] at hx
  have hmem : x ∈ Set.range (X.fromSpecStalk y) := ⟨_, hx⟩
  rw [Scheme.range_fromSpecStalk] at hmem
  exact hmem

end OMA.Sol309673

theorem OMA.solution : type_of% @OMA.S_mo_309673.main := by
  intro X _ _ _ _ x y hy hsub
  exact hy (specializes_iff_mem_closure.1 (OMA.Sol309673.key X x y hsub))
