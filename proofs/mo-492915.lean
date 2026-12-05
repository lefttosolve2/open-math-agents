import OMAStatements.S_mo_492915
import Mathlib

/-
Disproof. The statement quantifies over every graded algebra, including the zero ring
`A = PUnit` (trivially graded) over `k = ℚ`. Over the zero ring every module is zero, so the
category of cochain complexes has exactly one morphism between any two objects, the
quasi-isomorphisms are isomorphisms, and the constant functor to a one-object category with
hom-types `PUnit` in an arbitrary universe is a localization: this gives a `HasDerivedCategory`
instance in every universe. Every object of the derived category, hence of `Dfd ℚ PUnit`, is a
zero object, so `Dfd ℚ PUnit` has a zero object and finite coproducts. The definition of
`IsIndecomposable` admits zero objects, so the zero object is a coproduct of `n` indecomposables
for every `n`; comparing a decomposition of length `n` with one of length `n + 1` contradicts the
uniqueness clause of `IsKrullSchmidtCategory`.
-/

open CategoryTheory CategoryTheory.Limits

namespace D492915

open ZeroObject

universe w

/-- The type of objects of a one-object category. -/
inductive One : Type 1
  | pt

/-- The one-object category whose only hom-type is `PUnit`, in an arbitrary universe. -/
abbrev oneCat : Category.{w} One where
  Hom _ _ := PUnit.{w+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The zero ring. -/
abbrev R : Type := PUnit.{1}

/-- Modules over the zero ring. -/
abbrev M := ModuleCat.{0} R

theorem isZero_mod (X : M) : IsZero X := by
  have : Subsingleton X := Module.subsingleton R X
  exact ModuleCat.isZero_of_subsingleton X

instance homSub (K L : CochainComplex M ℤ) : Subsingleton (K ⟶ L) := ⟨fun f g => by
  apply HomologicalComplex.hom_ext
  intro i
  exact (isZero_mod (L.X i)).eq_of_tgt _ _⟩

/-- A derived category of modules over the zero ring, with morphisms in an arbitrary universe. -/
noncomputable abbrev hasDC : HasDerivedCategory.{w} M :=
  letI : Category.{w} One := oneCat.{w}
  { D := One
    L := (Functor.const _).obj One.pt
    hL := by
      have hF : ((Functor.const (CochainComplex M ℤ)).obj One.pt).IsEquivalence :=
        { faithful := ⟨fun {_ _} a b _ => Subsingleton.elim a b⟩
          full := ⟨fun _ => ⟨0, rfl⟩⟩
          essSurj := ⟨fun Y => by cases Y; exact ⟨0, ⟨Iso.refl _⟩⟩⟩ }
      exact Functor.IsLocalization.of_isEquivalence _ _ (fun _ _ _ _ =>
        ⟨⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩) }

section

variable [HasDerivedCategory.{w} M]

theorem isZero_dc (X : DerivedCategory M) : IsZero X := by
  have hK : IsZero (DerivedCategory.Q.objPreimage X) := by
    rw [IsZero.iff_id_eq_zero]; exact Subsingleton.elim _ _
  exact (DerivedCategory.Q.map_isZero hK).of_iso (DerivedCategory.Q.objObjPreimageIso X).symm

theorem hfd (X : DerivedCategory M) :
    OMA.S_mo_492915.HasFiniteDimensionalTotalCohomology ℚ R X := by
  refine ⟨?_, ?_⟩
  · have : {n : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor M n).obj X)} = ∅ := by
      ext n
      simp [isZero_mod]
    rw [this]; exact Set.finite_empty
  · intro n N
    have : Subsingleton N := Module.subsingleton R N
    letI := ModuleCat.moduleOfAlgebraModule (k := ℚ) N
    exact Module.Finite.of_finite

/-- The category `D_fd` of the zero ring. -/
abbrev E := OMA.S_mo_492915.Dfd ℚ R

theorem isZeroE (X : E) : IsZero X :=
  ⟨fun _ => ⟨⟨⟨ObjectProperty.homMk 0⟩,
      fun _ => ObjectProperty.hom_ext _ ((isZero_dc X.obj).eq_of_src _ _)⟩⟩,
    fun _ => ⟨⟨⟨ObjectProperty.homMk 0⟩,
      fun _ => ObjectProperty.hom_ext _ ((isZero_dc X.obj).eq_of_tgt _ _)⟩⟩⟩

/-- An object of `D_fd` of the zero ring. -/
noncomputable def X0 : E := ⟨0, hfd 0⟩

theorem hzo : HasZeroObject E := ⟨⟨X0, isZeroE _⟩⟩

theorem hfc : HasFiniteCoproducts E :=
  ⟨fun _ => ⟨fun _ => ⟨⟨
    { cocone :=
        { pt := X0
          ι :=
            { app := fun _ => (isZeroE X0).from_ _
              naturality := fun _ _ _ => (isZeroE X0).eq_of_tgt _ _ } }
      isColimit :=
        { desc := fun _ => (isZeroE X0).to_ _
          fac := fun _ _ => (isZeroE _).eq_of_src _ _
          uniq := fun _ _ _ => (isZeroE X0).eq_of_src _ _ } }⟩⟩⟩⟩

end

/-- The grading of the zero ring with every component the whole ring. -/
def σ0 : ℤ → Submodule ℚ R := fun _ => ⊤

instance subDS : Subsingleton (DirectSum ℤ fun i => σ0 i) := ⟨fun a b => by
  apply DFinsupp.ext
  intro i
  exact Subsingleton.elim _ _⟩

noncomputable instance gr : GradedAlgebra σ0 where
  one_mem := Submodule.mem_top
  mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
  decompose' := fun _ => 0
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _

end D492915

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492915.main) := by
  intro h
  have h1 := @h ℚ D492915.R _ _ _ D492915.σ0 D492915.gr D492915.hasDC
    (@D492915.hzo D492915.hasDC) (@D492915.hfc D492915.hasDC)
  obtain ⟨n, Y, hY, ⟨e⟩, hu⟩ := h1 (@D492915.X0 D492915.hasDC)
  obtain ⟨e, _⟩ := hu (n + 1) (fun _ => @D492915.X0 D492915.hasDC)
    (fun _ Y _ _ => Or.inl (@D492915.isZeroE D492915.hasDC Y))
    ⟨(@D492915.isZeroE D492915.hasDC _).iso (@D492915.isZeroE D492915.hasDC _)⟩
  have := Fin.equiv_iff_eq.mp ⟨e⟩
  omega
