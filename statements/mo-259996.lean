import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Characterization of locally trivial torsors in terms of effective descent

Formalization of MathOverflow 259996 ("Characterization of torsors which are locally trivial in
terms of descent").

Let `C` be a finitely complete category and `G` an internal group in `C`. For any object `B : C`,
the projection `B ⨯ G ⟶ B` (canonically isomorphic to `π₂ : G ⨯ B ⟶ B`, represented in Mathlib by
`(Over.star B).obj G`) is an internal group in `Over B`, and a `G`-bundle over `B` is an object
`A : Over B` equipped with a `ModObj` action of `(Over.star B).obj G` in `Over B`.

A morphism `p : U ⟶ B` is an effective descent morphism if the comparison functor from `Over B`
to the category of Eilenberg-Moore algebras for the adjunction `Over.map p ⊣ Over.pullback p` is
an equivalence of categories.

We state that a `G`-bundle `A : Over B` is locally trivial (there exists an effective descent
morphism `p : U ⟶ B` pulling `A` back to a trivial `G`-torsor over `U`) if and only if there exists
an effective descent morphism `p : U ⟶ B` such that `p^* A` admits a global section over `U` and
the canonical map `G × A ⟶ A ×_B A` is an isomorphism of `G`-bundles over `A`.
-/

noncomputable section

open CategoryTheory Category Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace OMA.S_mo_259996

section OverCartesian

variable {C : Type*} [Category C] [HasPullbacks C]

/-- Local Cartesian monoidal structure on `Over X` via pullbacks. -/
scoped instance instCartesianOver (X : C) : CartesianMonoidalCategory (Over X) :=
  Over.cartesianMonoidalCategory X

/-- Local braided structure on `Over X` induced by pullbacks. -/
scoped instance instBraidedOver (X : C) : BraidedCategory (Over X) :=
  Over.braidedCategory X

end OverCartesian

section Bundles

variable {C : Type*} [Category C] [HasFiniteLimits C] [CartesianMonoidalCategory C]

/-- The constant internal group `B ⨯ G ⟶ B` in `Over B` (canonically isomorphic to `G ⨯ B ⟶ B`). -/
def internalGroupOver (B G : C) : Over B :=
  (Over.star B).obj G

/-- Functoriality of `Over.star B` as a monoidal functor preserving finite products. -/
scoped instance instMonoidalOverStar (B : C) : (Over.star B).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts (Over.star B)

/-- The constant bundle `(Over.star B).obj G` is an internal group in `Over B`. -/
scoped instance instGrpObjInternalGroupOver (B G : C) [GrpObj G] :
    GrpObj (internalGroupOver B G) :=
  ((Over.star B).mapGrp.obj ⟨G⟩).grp

/-- Canonical isomorphism `internalGroupOver X G ≅ (Over.pullback f).obj (internalGroupOver Y G)`
obtained by uniqueness of right adjoints to `Over.forget X`. -/
def starPullbackIso {X Y : C} (f : X ⟶ Y) (G : C) :
    internalGroupOver X G ≅ (Over.pullback f).obj (internalGroupOver Y G) :=
  (Adjunction.rightAdjointUniq (Over.forgetAdjStar X)
    ((Over.mapPullbackAdj f).comp (Over.forgetAdjStar Y))).app G

/-- Compatibility of `starPullbackIso` with the group/monoid object structures in `Over X`. -/
scoped instance instIsMonHomStarPullbackIso {X Y : C} (f : X ⟶ Y) (G : C) [GrpObj G] :
    @IsMonHom (Over X) _ _ (internalGroupOver X G) ((Over.pullback f).obj (internalGroupOver Y G))
      _ ((Over.pullback f).mapMon.obj ⟨internalGroupOver Y G⟩).mon
      (starPullbackIso f G).hom := by
  let _ : MonObj ((Over.pullback f).obj (internalGroupOver Y G)) :=
    ((Over.pullback f).mapMon.obj ⟨internalGroupOver Y G⟩).mon
  let adj₁ := Over.forgetAdjStar (C := C) X
  let adj₂ := (Over.mapPullbackAdj f).comp (Over.forgetAdjStar (C := C) Y)
  let α : Over.star X ≅ Over.star Y ⋙ Over.pullback f :=
    Adjunction.rightAdjointUniq adj₁ adj₂
  refine ⟨?_, ?_⟩
  · change (Functor.LaxMonoidal.ε (Over.star X) ≫ (Over.star X).map η[G]) ≫ α.hom.app G =
      Functor.LaxMonoidal.ε (Over.pullback f) ≫
        (Over.pullback f).map (Functor.LaxMonoidal.ε (Over.star Y) ≫ (Over.star Y).map η[G])
    rw [Category.assoc, α.hom.naturality, ← Category.assoc]
    simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, ← Category.assoc]
    congr 1
    rw [← cancel_mono ((Over.pullback f).map (preservesTerminalIso (Over.star Y)).hom)]
    rw [← cancel_mono (preservesTerminalIso (Over.pullback f)).hom]
    exact toUnit_unique _ _
  · dsimp only [internalGroupOver]
    change (Functor.LaxMonoidal.μ (Over.star X) G G ≫ (Over.star X).map μ[G]) ≫ α.hom.app G =
      (α.hom.app G ⊗ₘ α.hom.app G) ≫
        Functor.LaxMonoidal.μ (Over.pullback f) ((Over.star Y).obj G) ((Over.star Y).obj G) ≫
        (Over.pullback f).map (Functor.LaxMonoidal.μ (Over.star Y) G G ≫ (Over.star Y).map μ[G])
    rw [Category.assoc, α.hom.naturality]
    simp only [Functor.comp_obj, Functor.comp_map, ← Category.assoc]
    have hμ : Functor.LaxMonoidal.μ (Over.star X) G G ≫ α.hom.app (G ⊗ G) =
        (α.hom.app G ⊗ₘ α.hom.app G) ≫
          Functor.LaxMonoidal.μ (Over.pullback f) ((Over.star Y).obj G) ((Over.star Y).obj G) ≫
          (Over.pullback f).map (Functor.LaxMonoidal.μ (Over.star Y) G G) := by
      have hpc :
          (prodComparisonIso (Over.star X) G G).hom ≫ (α.hom.app G ⊗ₘ α.hom.app G) =
            α.hom.app (G ⊗ G) ≫
              (Over.pullback f).map (prodComparisonIso (Over.star Y) G G).hom ≫
              (prodComparisonIso (Over.pullback f)
                ((Over.star Y).obj G) ((Over.star Y).obj G)).hom := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [CartesianMonoidalCategory.prodComparison, α, ← Functor.map_comp]
        · simp [CartesianMonoidalCategory.prodComparison, α, ← Functor.map_comp]
      have hpcInv :
          (prodComparisonIso (Over.star X) G G).inv ≫ α.hom.app (G ⊗ G) =
            (α.hom.app G ⊗ₘ α.hom.app G) ≫
              (prodComparisonIso (Over.pullback f)
                ((Over.star Y).obj G) ((Over.star Y).obj G)).inv ≫
              (Over.pullback f).map (prodComparisonIso (Over.star Y) G G).inv := by
        rw [Iso.inv_comp_eq]
        calc
          α.hom.app (G ⊗ G)
              = (α.hom.app (G ⊗ G) ≫
                  (Over.pullback f).map (prodComparisonIso (Over.star Y) G G).hom ≫
                  (prodComparisonIso (Over.pullback f)
                    ((Over.star Y).obj G) ((Over.star Y).obj G)).hom) ≫
                  (prodComparisonIso (Over.pullback f)
                    ((Over.star Y).obj G) ((Over.star Y).obj G)).inv ≫
                  (Over.pullback f).map (prodComparisonIso (Over.star Y) G G).inv := by
                simp only [Category.assoc, Iso.hom_inv_id_assoc, ← (Over.pullback f).map_comp,
                  Iso.hom_inv_id, (Over.pullback f).map_id]
                dsimp only [Functor.comp_obj]
                rw [Category.comp_id]
          _ = (prodComparisonIso (Over.star X) G G).hom ≫ (α.hom.app G ⊗ₘ α.hom.app G) ≫
                  (prodComparisonIso (Over.pullback f)
                    ((Over.star Y).obj G) ((Over.star Y).obj G)).inv ≫
                  (Over.pullback f).map (prodComparisonIso (Over.star Y) G G).inv := by
                rw [← hpc, Category.assoc]
      simpa only [Functor.Monoidal.μ_of_cartesianMonoidalCategory] using hpcInv
    simp only [Functor.map_comp, Category.assoc]
    slice_lhs 1 2 => rw [hμ]
    simp only [Category.assoc]

/-- Pullback of a `ModObj` along `Over.pullback f`, acting via `(Over.pullback f).obj M`. -/
abbrev mapModObj {X Y : C} (f : X ⟶ Y) (M : Over Y) [MonObj M]
    (A : Over Y) [ModObj M A] :
    letI : MonObj ((Over.pullback f).obj M) := ((Over.pullback f).mapMon.obj ⟨M⟩).mon
    ModObj ((Over.pullback f).obj M) ((Over.pullback f).obj A) :=
  letI : MonObj ((Over.pullback f).obj M) := ((Over.pullback f).mapMon.obj ⟨M⟩).mon
  { smul := Functor.LaxMonoidal.μ (Over.pullback f) M A ≫ (Over.pullback f).map γ[M, A]
    one_smul := by
      dsimp
      change ((Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map η[M]) ▷
        (Over.pullback f).obj A) ≫
        Functor.LaxMonoidal.μ (Over.pullback f) M A ≫ (Over.pullback f).map γ[M, A] = _
      rw [comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
        ← Functor.map_comp, ModObj.one_smul_self]
      exact (Functor.LaxMonoidal.left_unitality (Over.pullback f) A).symm
    mul_smul := by
      dsimp
      change ((Functor.LaxMonoidal.μ (Over.pullback f) M M ≫ (Over.pullback f).map μ[M]) ▷
        (Over.pullback f).obj A) ≫
        Functor.LaxMonoidal.μ (Over.pullback f) M A ≫ (Over.pullback f).map γ[M, A] = _
      simp_rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc]
      slice_lhs 3 4 => rw [← Functor.map_comp, ModObj.mul_smul_self]
      simp [MonoidalCategory.whiskerLeft_comp] }

/-- Restriction of scalars along a monoid morphism `e : M' ⟶ M` in a monoidal category. -/
abbrev restrictModObj {D : Type*} [Category D] [MonoidalCategory D]
    {M' M X : D} [MonObj M'] [MonObj M] (e : M' ⟶ M) [IsMonHom e] [ModObj M X] :
    ModObj M' X where
  smul := (e ▷ X) ≫ γ[M, X]
  one_smul := by
    dsimp
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom]
    exact ModObj.one_smul_self (M := M) X
  mul_smul := by
    dsimp
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight_assoc,
      ModObj.mul_smul_self (M := M) X]
    rw [← tensorHom_id, MonoidalCategory.associator_naturality_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 1
    rw [tensorHom_id e, tensorHom_def_assoc, ← whisker_exchange_assoc]
    have hex : e ▷ (M ⊗ X) ≫ M ◁ γ[M, X] = M' ◁ γ[M, X] ≫ e ▷ X :=
      (whisker_exchange e γ[M, X]).symm
    congr 1
    rw [← Category.assoc, hex, Category.assoc]

/-- Pullback of a `G`-bundle `A : Over Y` along `f : X ⟶ Y` as a `ModObj` over
`internalGroupOver X G`. -/
abbrev pullbackModObj {X Y : C} (f : X ⟶ Y) (G : C) [GrpObj G]
    (A : Over Y) [ModObj (internalGroupOver Y G) A] :
    ModObj (internalGroupOver X G) ((Over.pullback f).obj A) :=
  letI : MonObj ((Over.pullback f).obj (internalGroupOver Y G)) :=
    ((Over.pullback f).mapMon.obj ⟨internalGroupOver Y G⟩).mon
  letI : ModObj ((Over.pullback f).obj (internalGroupOver Y G)) ((Over.pullback f).obj A) :=
    mapModObj f (internalGroupOver Y G) A
  restrictModObj (starPullbackIso f G).hom

/-- A `G`-bundle `A` over `B` is a trivial `G`-torsor over `B` if it is isomorphic (as a
`G`-bundle over `B`) to `internalGroupOver B G` with its regular multiplication action. -/
def IsTrivialGTorsor (B G : C) [GrpObj G]
    (A : Over B) [ModObj (internalGroupOver B G) A] : Prop :=
  letI : ModObj (internalGroupOver B G) (internalGroupOver B G) :=
    ModObj.regular (internalGroupOver B G)
  ∃ e : A ≅ internalGroupOver B G, IsModHom (internalGroupOver B G) e.hom

/-- A morphism `p : U ⟶ B` is an effective descent morphism if `Over.pullback p` is monadic,
i.e., the comparison functor for `Over.map p ⊣ Over.pullback p` is an equivalence. -/
def IsEffectiveDescent {U B : C} (p : U ⟶ B) : Prop :=
  (Monad.comparison (Over.mapPullbackAdj p)).IsEquivalence

/-- The diagonal global section `A ⟶ A ×_B A` of `A^* A` over `A`. -/
def diagSection {B : C} (A : Over B) :
    𝟙_ (Over A.left) ⟶ (Over.pullback A.hom).obj A :=
  Over.homMk (pullback.lift (𝟙 A.left) (𝟙 A.left) rfl)
    (by dsimp [Over.tensorUnit_hom]; exact pullback.lift_snd _ _ _)

/-- The canonical morphism `G × A ⟶ A ×_B A` of `G`-bundles over `A`, acting on the diagonal
section of `A^* A` over `A`. -/
def canonicalBundleMap {G B : C} [GrpObj G] (A : Over B) [ModObj (internalGroupOver B G) A] :
    ({ X := internalGroupOver A.left G, mod := ModObj.regular (internalGroupOver A.left G) } :
        Mod (Over A.left) (internalGroupOver A.left G)) ⟶
      { X := (Over.pullback A.hom).obj A, mod := pullbackModObj A.hom G A } :=
  letI : ModObj (internalGroupOver A.left G) ((Over.pullback A.hom).obj A) :=
    pullbackModObj A.hom G A
  let f : internalGroupOver A.left G ⟶ (Over.pullback A.hom).obj A :=
    lift (𝟙 (internalGroupOver A.left G)) (toUnit _ ≫ diagSection A) ≫
      γ[internalGroupOver A.left G, (Over.pullback A.hom).obj A]
  { hom := f
    isModHom := by
      let _ : ModObj (internalGroupOver A.left G) (internalGroupOver A.left G) :=
        ModObj.regular (internalGroupOver A.left G)
      constructor
      dsimp [f]
      change μ[internalGroupOver A.left G] ≫
          lift (𝟙 (internalGroupOver A.left G)) (toUnit _ ≫ diagSection A) ≫
            γ[internalGroupOver A.left G, (Over.pullback A.hom).obj A] =
        (internalGroupOver A.left G ◁
          (lift (𝟙 (internalGroupOver A.left G)) (toUnit _ ≫ diagSection A) ≫
            γ[internalGroupOver A.left G, (Over.pullback A.hom).obj A])) ≫
          γ[internalGroupOver A.left G, (Over.pullback A.hom).obj A]
      rw [comp_lift_assoc, Category.comp_id]
      have hu : μ[internalGroupOver A.left G] ≫ toUnit (internalGroupOver A.left G) ≫
          diagSection A =
          toUnit (internalGroupOver A.left G ⊗ internalGroupOver A.left G) ≫
            diagSection A := by
        rw [← Category.assoc]; congr 1; apply toUnit_unique
      rw [hu]
      symm
      have hassoc :
          internalGroupOver A.left G ◁
              γ[internalGroupOver A.left G, (Over.pullback A.hom).obj A] ≫
            γ[internalGroupOver A.left G, (Over.pullback A.hom).obj A] =
          (α_ (internalGroupOver A.left G) (internalGroupOver A.left G)
              ((Over.pullback A.hom).obj A)).inv ≫
            (μ[internalGroupOver A.left G] ▷ (Over.pullback A.hom).obj A) ≫
            γ[internalGroupOver A.left G, (Over.pullback A.hom).obj A] :=
        ((Iso.inv_comp_eq _).mpr
          (ModObj.mul_smul_self (M := internalGroupOver A.left G)
            ((Over.pullback A.hom).obj A))).symm
      rw [whiskerLeft_comp_assoc, hassoc]
      have hsq :
          (internalGroupOver A.left G ◁
              lift (𝟙 (internalGroupOver A.left G))
                (toUnit (internalGroupOver A.left G) ≫ diagSection A)) ≫
            (α_ (internalGroupOver A.left G) (internalGroupOver A.left G)
              ((Over.pullback A.hom).obj A)).inv ≫
            (μ[internalGroupOver A.left G] ▷ (Over.pullback A.hom).obj A) =
          lift μ[internalGroupOver A.left G]
            (toUnit (internalGroupOver A.left G ⊗ internalGroupOver A.left G) ≫
              diagSection A) := by
        apply CartesianMonoidalCategory.hom_ext
        · have hid :
              (internalGroupOver A.left G ◁
                  lift (𝟙 (internalGroupOver A.left G))
                    (toUnit (internalGroupOver A.left G) ≫ diagSection A)) ≫
                (α_ (internalGroupOver A.left G) (internalGroupOver A.left G)
                  ((Over.pullback A.hom).obj A)).inv ≫
                fst (internalGroupOver A.left G ⊗ internalGroupOver A.left G)
                  ((Over.pullback A.hom).obj A) =
              𝟙 (internalGroupOver A.left G ⊗ internalGroupOver A.left G) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          simp only [Category.assoc, lift_fst, whiskerRight_fst]
          slice_lhs 1 3 => exact hid
          rw [Category.id_comp]
        · simp
      rw [← Category.assoc, ← Category.assoc]
      slice_lhs 1 3 => exact hsq }

end Bundles

theorem main :
    ∀ {C : Type*} [Category C] [HasFiniteLimits C] [CartesianMonoidalCategory C]
      {G B : C} [GrpObj G] (A : Over B) [ModObj (internalGroupOver B G) A],
      (∃ (U : C) (p : U ⟶ B),
          IsEffectiveDescent p ∧
          @IsTrivialGTorsor C _ _ _ U G _ ((Over.pullback p).obj A)
            (pullbackModObj p G A)) ↔
      (∃ (U : C) (p : U ⟶ B),
          IsEffectiveDescent p ∧
          Nonempty (𝟙_ (Over U) ⟶ (Over.pullback p).obj A) ∧
          IsIso (canonicalBundleMap (G := G) A)) := by
  sorry

end OMA.S_mo_259996
