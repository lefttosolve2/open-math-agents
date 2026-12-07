import OMAStatements.S_mo_457815
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open CategoryTheory MonoidalCategory UniformSpace MeasureTheory
open scoped TensorProduct ENNReal ComplexInnerProductSpace

namespace Mo457815Proof

open OMA.S_mo_457815

universe u

/-! ### Part A: Categorical predicate and invariance under unitary symmetric monoidal `†`-equivalence -/

/-- A special cocommutative Frobenius `†`-coalgebra `(R, δ)` in a symmetric monoidal `†`-category
`C` that is nonzero and whose right module homomorphisms `V ⊗ R ⟶ R` separate morphisms into
`V ⊗ R` for every object `V` (abstract Fell absorption). -/
def IsDiscreteRegularData (C : SymMonoidalDaggerCat.{u}) (R : C.Obj) (δ : R ⟶ R ⊗ R) : Prop :=
  let m : R ⊗ R ⟶ R := C.dagger δ
  ¬ Subsingleton (R ⟶ R) ∧
  δ ≫ m = 𝟙 R ∧
  δ ≫ (δ ⊗ₘ 𝟙 R) ≫ (α_ R R R).hom = δ ≫ (𝟙 R ⊗ₘ δ) ∧
  δ ≫ (β_ R R).hom = δ ∧
  (δ ⊗ₘ 𝟙 R) ≫ (α_ R R R).hom ≫ (𝟙 R ⊗ₘ m) = m ≫ δ ∧
  ∀ (V T : C.Obj) (a b : T ⟶ V ⊗ R), a ≠ b →
    ∃ π : V ⊗ R ⟶ R,
      (α_ V R R).hom ≫ (𝟙 V ⊗ₘ m) ≫ π = (π ⊗ₘ 𝟙 R) ≫ m ∧ a ≫ π ≠ b ≫ π

/-- Purely categorical characterization of `Rep(G)` for discrete `G`. -/
def HasDiscreteRegularObject (C : SymMonoidalDaggerCat.{u}) : Prop :=
  ∃ (R : C.Obj) (δ : R ⟶ R ⊗ R), IsDiscreteRegularData C R δ

/-- Commutativity of `m = C.dagger δ` from cocommutativity of `δ`. -/
lemma IsDiscreteRegularData.mul_comm {C : SymMonoidalDaggerCat.{u}} {R : C.Obj} {δ : R ⟶ R ⊗ R}
    (h : IsDiscreteRegularData C R δ) : (β_ R R).hom ≫ C.dagger δ = C.dagger δ := by
  have h1 := congrArg C.dagger h.2.2.2.1
  rw [C.dagger_comp, C.dagger_braiding, ← SymmetricCategory.braiding_swap_eq_inv_braiding R R] at h1
  exact h1

/-- Associativity of `m = C.dagger δ` from coassociativity of `δ`. -/
lemma IsDiscreteRegularData.mul_assoc {C : SymMonoidalDaggerCat.{u}} {R : C.Obj} {δ : R ⟶ R ⊗ R}
    (h : IsDiscreteRegularData C R δ) :
    (α_ R R R).hom ≫ (𝟙 R ⊗ₘ C.dagger δ) ≫ C.dagger δ =
      (C.dagger δ ⊗ₘ 𝟙 R) ≫ C.dagger δ := by
  have h1 := congrArg C.dagger h.2.2.1
  simp only [C.dagger_comp, C.dagger_tensorHom, C.dagger_id, C.dagger_associator,
    Category.assoc] at h1
  have h2 := congrArg ((α_ R R R).hom ≫ ·) h1
  simpa only [Iso.hom_inv_id_assoc, Category.assoc] using h2.symm

/-- Adjoint of a right `δ`-comodule morphism is a right `C.dagger δ`-module morphism. -/
lemma rightModule_of_comodule {C : SymMonoidalDaggerCat.{u}} {V R : C.Obj}
    (δ : R ⟶ R ⊗ R) (ι : R ⟶ V ⊗ R)
    (h : δ ≫ (ι ⊗ₘ 𝟙 R) ≫ (α_ V R R).hom = ι ≫ (𝟙 V ⊗ₘ δ)) :
    (α_ V R R).hom ≫ (𝟙 V ⊗ₘ C.dagger δ) ≫ C.dagger ι =
      (C.dagger ι ⊗ₘ 𝟙 R) ≫ C.dagger δ := by
  have h1 := congrArg C.dagger h
  simp only [C.dagger_comp, C.dagger_tensorHom, C.dagger_id, C.dagger_associator,
    Category.assoc] at h1
  have h2 := congrArg ((α_ V R R).hom ≫ ·) h1
  simpa only [Iso.hom_inv_id_assoc, Category.assoc] using h2.symm

/-- Transport of `IsDiscreteRegularData` along a unitary isomorphism `u : R ⟶ R'`. -/
lemma IsDiscreteRegularData.of_unitary {C : SymMonoidalDaggerCat.{u}} {R R' : C.Obj}
    {δ : R ⟶ R ⊗ R} (h : IsDiscreteRegularData C R δ)
    (u : R ⟶ R') (hu₁ : u ≫ C.dagger u = 𝟙 R) (hu₂ : C.dagger u ≫ u = 𝟙 R') :
    IsDiscreteRegularData C R' (C.dagger u ≫ δ ≫ (u ⊗ₘ u)) := by
  rcases h with ⟨hns, hspec, hcoass, hcocm, hfrob, hsep⟩
  set v := C.dagger u
  set m := C.dagger δ
  set δ' : R' ⟶ R' ⊗ R' := v ≫ δ ≫ (u ⊗ₘ u)
  have hm' : C.dagger δ' = (v ⊗ₘ v) ≫ m ≫ u := by
    simp only [δ', v, m, C.dagger_comp, C.dagger_tensorHom, C.dagger_dagger, Category.assoc]
  have huv_t : (u ⊗ₘ u) ≫ (v ⊗ₘ v) = 𝟙 (R ⊗ R) := by
    rw [tensorHom_comp_tensorHom, hu₁, id_tensorHom_id]
  have hvu_t : (v ⊗ₘ v) ≫ (u ⊗ₘ u) = 𝟙 (R' ⊗ R') := by
    rw [tensorHom_comp_tensorHom, hu₂, id_tensorHom_id]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsub
    apply hns
    refine ⟨fun f g => ?_⟩
    have hfg : v ≫ f ≫ u = v ≫ g ≫ u := Subsingleton.elim _ _
    have := congrArg (fun k => u ≫ k ≫ v) hfg
    simp only [Category.assoc, hu₁, Category.comp_id] at this
    simpa only [← Category.assoc u v, hu₁, Category.id_comp] using this
  · rw [hm']
    simp only [δ', Category.assoc]
    rw [← Category.assoc (u ⊗ₘ u), huv_t, Category.id_comp, ← Category.assoc δ, hspec,
      Category.id_comp, hu₂]
  · have hL : δ' ≫ (δ' ⊗ₘ 𝟙 R') ≫ (α_ R' R' R').hom =
        v ≫ (δ ≫ (δ ⊗ₘ 𝟙 R) ≫ (α_ R R R).hom) ≫ (u ⊗ₘ (u ⊗ₘ u)) := by
      have h1 : (u ⊗ₘ u) ≫ (δ' ⊗ₘ 𝟙 R') = (δ ⊗ₘ 𝟙 R) ≫ ((u ⊗ₘ u) ⊗ₘ u) := by
        simp only [δ', tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
        rw [← Category.assoc u v, hu₁, Category.id_comp]
      simp only [δ', Category.assoc]
      rw [← Category.assoc (u ⊗ₘ u), h1, Category.assoc, associator_naturality]
    have hR : δ' ≫ (𝟙 R' ⊗ₘ δ') = v ≫ (δ ≫ (𝟙 R ⊗ₘ δ)) ≫ (u ⊗ₘ (u ⊗ₘ u)) := by
      have h2 : (u ⊗ₘ u) ≫ (𝟙 R' ⊗ₘ δ') = (𝟙 R ⊗ₘ δ) ≫ (u ⊗ₘ (u ⊗ₘ u)) := by
        simp only [δ', tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
        rw [← Category.assoc u v, hu₁, Category.id_comp]
      simp only [δ', Category.assoc]
      rw [h2]
    rw [hL, hcoass, hR]
  · simp only [δ', Category.assoc, BraidedCategory.braiding_naturality]
    rw [← Category.assoc δ, hcocm]
  · rw [hm']
    have h1 : (δ' ⊗ₘ 𝟙 R') = (v ⊗ₘ v) ≫ (δ ⊗ₘ 𝟙 R) ≫ ((u ⊗ₘ u) ⊗ₘ u) := by
      simp only [δ', tensorHom_comp_tensorHom, Category.id_comp, hu₂]
    have h2 : (𝟙 R' ⊗ₘ ((v ⊗ₘ v) ≫ m ≫ u)) = (v ⊗ₘ (v ⊗ₘ v)) ≫ (𝟙 R ⊗ₘ m) ≫ (u ⊗ₘ u) := by
      simp only [tensorHom_comp_tensorHom, Category.id_comp, hu₂]
    have h3 : (u ⊗ₘ (u ⊗ₘ u)) ≫ (v ⊗ₘ (v ⊗ₘ v)) = 𝟙 (R ⊗ (R ⊗ R)) := by
      rw [tensorHom_comp_tensorHom, hu₁, huv_t, id_tensorHom_id]
    rw [h1, h2]
    simp only [Category.assoc]
    rw [← Category.assoc ((u ⊗ₘ u) ⊗ₘ u), associator_naturality, Category.assoc,
      ← Category.assoc (u ⊗ₘ (u ⊗ₘ u)), h3, Category.id_comp,
      ← Category.assoc (δ ⊗ₘ 𝟙 R), ← Category.assoc ((δ ⊗ₘ 𝟙 R) ≫ (α_ R R R).hom),
      Category.assoc (δ ⊗ₘ 𝟙 R), hfrob]
    simp only [δ', Category.assoc]
    rw [← Category.assoc u v, hu₁, Category.id_comp]
  · rw [hm']
    intro V T a b hab
    have hab' : a ≫ (𝟙 V ⊗ₘ v) ≠ b ≫ (𝟙 V ⊗ₘ v) := by
      intro heq
      apply hab
      have := congrArg (· ≫ (𝟙 V ⊗ₘ u)) heq
      simpa only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, hu₂,
        id_tensorHom_id, Category.comp_id] using this
    obtain ⟨π, hπ, hne⟩ := hsep V T _ _ hab'
    refine ⟨(𝟙 V ⊗ₘ v) ≫ π ≫ u, ?_, ?_⟩
    · have hmid : (𝟙 V ⊗ₘ ((v ⊗ₘ v) ≫ m ≫ u)) ≫ (𝟙 V ⊗ₘ v) =
          (𝟙 V ⊗ₘ (v ⊗ₘ v)) ≫ (𝟙 V ⊗ₘ m) := by
        simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.assoc, hu₁]
      rw [← Category.assoc (𝟙 V ⊗ₘ _), hmid]
      simp only [Category.assoc]
      rw [← Category.assoc (α_ V R' R').hom, ← associator_naturality, Category.assoc,
        ← Category.assoc (α_ V R R).hom, ← Category.assoc ((α_ V R R).hom ≫ (𝟙 V ⊗ₘ m)),
        Category.assoc (α_ V R R).hom, hπ]
      have hL : ((𝟙 V ⊗ₘ v) ⊗ₘ v) ≫ (π ⊗ₘ 𝟙 R) = ((𝟙 V ⊗ₘ v) ≫ π) ⊗ₘ v := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
      have hR : (((𝟙 V ⊗ₘ v) ≫ π ≫ u) ⊗ₘ 𝟙 R') ≫ (v ⊗ₘ v) = ((𝟙 V ⊗ₘ v) ≫ π) ⊗ₘ v := by
        rw [tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hu₁,
          Category.comp_id]
      simp only [Category.assoc]
      rw [← Category.assoc ((𝟙 V ⊗ₘ v) ⊗ₘ v), hL,
        ← Category.assoc (((𝟙 V ⊗ₘ v) ≫ π ≫ u) ⊗ₘ 𝟙 R'), hR]
    · intro heq
      apply hne
      have := congrArg (· ≫ v) heq
      simpa only [Category.assoc, hu₁, Category.comp_id] using this

/-- Forward transport of `HasDiscreteRegularObject` along `SymMonoidalDaggerEquiv`. -/
lemma HasDiscreteRegularObject.map {C D : SymMonoidalDaggerCat.{u}}
    (e : SymMonoidalDaggerEquiv C D) (h : HasDiscreteRegularObject C) :
    HasDiscreteRegularObject D := by
  rcases e with ⟨F, unitary_essSurj, map_dagger, _, dagger_μ⟩
  rcases h with ⟨R, δ, hns, hspec, hcoass, hcocm, hfrob, hsep⟩
  set m : R ⊗ R ⟶ R := C.dagger δ
  set R' : D.Obj := F.obj R
  set δ' : R' ⟶ R' ⊗ R' := F.map δ ≫ Functor.OplaxMonoidal.δ F R R
  have hdδ : ∀ X Y : C.Obj,
      D.dagger (Functor.OplaxMonoidal.δ F X Y) = Functor.LaxMonoidal.μ F X Y := fun X Y => by
    rw [← dagger_μ X Y, D.dagger_dagger]
  have hm' : D.dagger δ' = Functor.LaxMonoidal.μ F R R ≫ F.map m := by
    simp only [δ', m, D.dagger_comp, hdδ, ← map_dagger]
  refine ⟨R', δ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsub
    apply hns
    exact ⟨fun f g => F.map_injective (Subsingleton.elim (F.map f) (F.map g))⟩
  · rw [hm']
    simp only [δ', Category.assoc]
    rw [← Category.assoc (Functor.OplaxMonoidal.δ F R R), Functor.Monoidal.δ_μ,
      Category.id_comp, ← F.map_comp, hspec, F.map_id]
  · simp only [δ', tensorHom_id, id_tensorHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.OplaxMonoidal.associativity,
      ← F.map_comp_assoc, ← F.map_comp_assoc, ← tensorHom_id, Category.assoc δ, hcoass,
      id_tensorHom, F.map_comp_assoc, Functor.OplaxMonoidal.δ_natural_right_assoc]
  · simp only [δ', Category.assoc]
    have hbr : Functor.OplaxMonoidal.δ F R R ≫ (β_ R' R').hom =
        F.map (β_ R R).hom ≫ Functor.OplaxMonoidal.δ F R R := by
      rw [← Category.id_comp (F.map (β_ R R).hom ≫ _), ← Functor.Monoidal.δ_μ F R R,
        Category.assoc, ← Category.assoc (Functor.LaxMonoidal.μ F R R),
        Functor.Braided.braided, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    rw [hbr, ← F.map_comp_assoc, hcocm]
  · rw [hm']
    have hass : (Functor.OplaxMonoidal.δ F R R ▷ R') ≫ (α_ R' R' R').hom ≫
        (R' ◁ Functor.LaxMonoidal.μ F R R) =
        Functor.LaxMonoidal.μ F (R ⊗ R) R ≫ F.map (α_ R R R).hom ≫
          Functor.OplaxMonoidal.δ F R (R ⊗ R) := by
      have h1 := congrArg (fun k => Functor.LaxMonoidal.μ F (R ⊗ R) R ≫ k ≫
        (R' ◁ Functor.LaxMonoidal.μ F R R)) (Functor.OplaxMonoidal.associativity F R R R)
      simpa only [R', Category.assoc, Functor.Monoidal.μ_δ_assoc,
        Functor.Monoidal.whiskerLeft_δ_μ, Category.comp_id] using h1
    simp only [δ', tensorHom_id, id_tensorHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [← Category.assoc (Functor.OplaxMonoidal.δ F R R ▷ R'),
      ← Category.assoc ((Functor.OplaxMonoidal.δ F R R ▷ R') ≫ (α_ R' R' R').hom),
      Category.assoc (Functor.OplaxMonoidal.δ F R R ▷ R'), hass]
    simp only [Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.OplaxMonoidal.δ_natural_right,
      ← F.map_comp_assoc, ← F.map_comp_assoc, ← tensorHom_id, ← id_tensorHom,
      Category.assoc (δ ⊗ₘ 𝟙 R), hfrob, F.map_comp_assoc]
  · rw [hm']
    intro V' T' a' b' hab'
    obtain ⟨V, uV, huV₁, huV₂⟩ := unitary_essSurj V'
    obtain ⟨T, uT, huT₁, huT₂⟩ := unitary_essSurj T'
    set vV : V' ⟶ F.obj V := D.dagger uV
    set vT : T' ⟶ F.obj T := D.dagger uT
    set φ : V' ⊗ R' ⟶ F.obj (V ⊗ R) := (vV ⊗ₘ 𝟙 R') ≫ Functor.LaxMonoidal.μ F V R
    set ψ : F.obj (V ⊗ R) ⟶ V' ⊗ R' := Functor.OplaxMonoidal.δ F V R ≫ (uV ⊗ₘ 𝟙 R')
    have hφψ : φ ≫ ψ = 𝟙 (V' ⊗ R') := by
      simp only [φ, ψ, Category.assoc]
      rw [← Category.assoc (Functor.LaxMonoidal.μ F V R), Functor.Monoidal.μ_δ, Category.id_comp,
        tensorHom_comp_tensorHom, huV₂, Category.id_comp, id_tensorHom_id]
    set a : T ⟶ V ⊗ R := F.preimage (uT ≫ a' ≫ φ)
    set b : T ⟶ V ⊗ R := F.preimage (uT ≫ b' ≫ φ)
    have hab : a ≠ b := by
      intro heq
      apply hab'
      have hmap : uT ≫ a' ≫ φ = uT ≫ b' ≫ φ := by
        simpa only [a, b, F.map_preimage] using congrArg F.map heq
      have := congrArg (fun k => vT ≫ k ≫ ψ) hmap
      simp only [Category.assoc, hφψ, Category.comp_id] at this
      simpa only [vT, ← Category.assoc (D.dagger uT) uT, huT₂, Category.id_comp] using this
    obtain ⟨π, hπ, hne⟩ := hsep V T a b hab
    refine ⟨φ ≫ F.map π, ?_, ?_⟩
    · have hnat : (𝟙 V' ⊗ₘ (Functor.LaxMonoidal.μ F R R ≫ F.map m)) ≫ (vV ⊗ₘ 𝟙 R') =
          (vV ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R')) ≫ (F.obj V ◁ Functor.LaxMonoidal.μ F R R) ≫
            (F.obj V ◁ F.map m) := by
        simp only [← id_tensorHom, id_tensorHom_id, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id, Category.assoc]
        rw [Category.comp_id]
      have hmid : (α_ (F.obj V) R' R').hom ≫
          (F.obj V ◁ Functor.LaxMonoidal.μ F R R) ≫
          (F.obj V ◁ F.map m) ≫ Functor.LaxMonoidal.μ F V R ≫ F.map π =
          (Functor.LaxMonoidal.μ F V R ▷ R') ≫ (F.map π ▷ R') ≫
          Functor.LaxMonoidal.μ F R R ≫ F.map m := by
        rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp,
          ← Functor.LaxMonoidal.associativity_assoc, ← F.map_comp, ← id_tensorHom,
          hπ, tensorHom_id, F.map_comp,
          ← Functor.LaxMonoidal.μ_natural_left_assoc]
      simp only [φ, Category.assoc]
      rw [← Category.assoc (𝟙 V' ⊗ₘ _), hnat]
      simp only [Category.assoc]
      rw [← Category.assoc (α_ V' R' R').hom, ← associator_naturality, Category.assoc, hmid]
      simp only [tensorHom_id, comp_whiskerRight, Category.assoc]
    · intro heq
      apply hne
      apply F.map_injective
      have h1 : a' ≫ φ ≫ F.map π = b' ≫ φ ≫ F.map π := by
        simpa only [Category.assoc] using heq
      simp only [F.map_comp, a, b, F.map_preimage, Category.assoc, h1]

/-- Reverse transport of `HasDiscreteRegularObject` along `SymMonoidalDaggerEquiv`. -/
lemma HasDiscreteRegularObject.comap {C D : SymMonoidalDaggerCat.{u}}
    (e : SymMonoidalDaggerEquiv C D) (h : HasDiscreteRegularObject D) :
    HasDiscreteRegularObject C := by
  rcases e with ⟨F, unitary_essSurj, map_dagger, _, dagger_μ⟩
  rcases h with ⟨R₀, δ₀, h₀⟩
  obtain ⟨R, u₀, hu₁, hu₂⟩ := unitary_essSurj R₀
  have hv₁ : D.dagger u₀ ≫ D.dagger (D.dagger u₀) = 𝟙 R₀ := by rwa [D.dagger_dagger]
  have hv₂ : D.dagger (D.dagger u₀) ≫ D.dagger u₀ = 𝟙 (F.obj R) := by rwa [D.dagger_dagger]
  rcases h₀.of_unitary (D.dagger u₀) hv₁ hv₂ with ⟨hns, hspec, hcoass, hcocm, hfrob, hsep⟩
  let R' : D.Obj := F.obj R
  let δ' : R' ⟶ R' ⊗ R' := D.dagger (D.dagger u₀) ≫ δ₀ ≫ (D.dagger u₀ ⊗ₘ D.dagger u₀)
  let m' : R' ⊗ R' ⟶ R' := D.dagger δ'
  let δ : R ⟶ R ⊗ R := F.preimage (δ' ≫ Functor.LaxMonoidal.μ F R R)
  let m : R ⊗ R ⟶ R := C.dagger δ
  have hδ : F.map δ = δ' ≫ Functor.LaxMonoidal.μ F R R := F.map_preimage _
  have hδ' : δ' = F.map δ ≫ Functor.OplaxMonoidal.δ F R R := by
    rw [hδ, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hm : F.map m = Functor.OplaxMonoidal.δ F R R ≫ m' := by
    simp only [m, map_dagger, hδ, D.dagger_comp, dagger_μ, m']
  have hm' : m' = Functor.LaxMonoidal.μ F R R ≫ F.map m := by
    rw [hm, ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
  refine ⟨R, δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsub
    apply hns
    refine ⟨fun f g => ?_⟩
    have : F.preimage f = F.preimage g := Subsingleton.elim _ _
    simpa only [F.map_preimage] using congrArg F.map this
  · apply F.map_injective
    rw [F.map_comp, F.map_id, hδ, hm, Category.assoc,
      ← Category.assoc (Functor.LaxMonoidal.μ F R R), Functor.Monoidal.μ_δ, Category.id_comp]
    exact hspec
  · apply F.map_injective
    have hcancel : ∀ x y : F.obj R ⟶ F.obj (R ⊗ (R ⊗ R)),
        x ≫ Functor.OplaxMonoidal.δ F R (R ⊗ R) ≫ (R' ◁ Functor.OplaxMonoidal.δ F R R) =
        y ≫ Functor.OplaxMonoidal.δ F R (R ⊗ R) ≫ (R' ◁ Functor.OplaxMonoidal.δ F R R) →
        x = y := fun x y hxy => by
      have := congrArg (fun k => k ≫ (R' ◁ Functor.LaxMonoidal.μ F R R) ≫
        Functor.LaxMonoidal.μ F R (R ⊗ R)) hxy
      simpa only [R', Category.assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
        Functor.Monoidal.δ_μ, Category.comp_id] using this
    apply hcancel
    have hL : F.map (δ ≫ (δ ⊗ₘ 𝟙 R) ≫ (α_ R R R).hom) ≫
        Functor.OplaxMonoidal.δ F R (R ⊗ R) ≫ (R' ◁ Functor.OplaxMonoidal.δ F R R) =
        δ' ≫ (δ' ⊗ₘ 𝟙 R') ≫ (α_ R' R' R').hom := by
      simp only [hδ', F.map_comp, tensorHom_id, comp_whiskerRight, Category.assoc]
      rw [← Functor.OplaxMonoidal.associativity, ← Functor.OplaxMonoidal.δ_natural_left_assoc]
    have hR : F.map (δ ≫ (𝟙 R ⊗ₘ δ)) ≫
        Functor.OplaxMonoidal.δ F R (R ⊗ R) ≫ (R' ◁ Functor.OplaxMonoidal.δ F R R) =
        δ' ≫ (𝟙 R' ⊗ₘ δ') := by
      simp only [hδ', F.map_comp, id_tensorHom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← Functor.OplaxMonoidal.δ_natural_right_assoc]
    rw [hL, hR]
    exact hcoass
  · apply F.map_injective
    rw [F.map_comp, hδ, Category.assoc, Functor.Braided.braided, ← Category.assoc]
    exact congrArg (· ≫ Functor.LaxMonoidal.μ F R R) hcocm
  · apply F.map_injective
    have hcancel' : ∀ x y : F.obj (R ⊗ R) ⟶ F.obj (R ⊗ R),
        Functor.LaxMonoidal.μ F R R ≫ x ≫ Functor.OplaxMonoidal.δ F R R =
        Functor.LaxMonoidal.μ F R R ≫ y ≫ Functor.OplaxMonoidal.δ F R R → x = y := fun x y hxy => by
      have := congrArg (fun k => Functor.OplaxMonoidal.δ F R R ≫ k ≫
        Functor.LaxMonoidal.μ F R R) hxy
      simpa only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.δ_μ,
        Category.comp_id] using this
    apply hcancel'
    have hass : (Functor.OplaxMonoidal.δ F R R ▷ R') ≫ (α_ R' R' R').hom ≫
        (R' ◁ Functor.LaxMonoidal.μ F R R) =
        Functor.LaxMonoidal.μ F (R ⊗ R) R ≫ F.map (α_ R R R).hom ≫
          Functor.OplaxMonoidal.δ F R (R ⊗ R) := by
      have h1 := congrArg (fun k => Functor.LaxMonoidal.μ F (R ⊗ R) R ≫ k ≫
        (R' ◁ Functor.LaxMonoidal.μ F R R)) (Functor.OplaxMonoidal.associativity F R R R)
      simpa only [R', Category.assoc, Functor.Monoidal.μ_δ_assoc,
        Functor.Monoidal.whiskerLeft_δ_μ, Category.comp_id] using h1
    have hL : Functor.LaxMonoidal.μ F R R ≫
        F.map ((δ ⊗ₘ 𝟙 R) ≫ (α_ R R R).hom ≫ (𝟙 R ⊗ₘ m)) ≫
        Functor.OplaxMonoidal.δ F R R =
        (δ' ⊗ₘ 𝟙 R') ≫ (α_ R' R' R').hom ≫ (𝟙 R' ⊗ₘ m') := by
      simp only [hδ', hm', F.map_comp, tensorHom_id, id_tensorHom, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.OplaxMonoidal.δ_natural_right,
        ← Category.assoc (Functor.OplaxMonoidal.δ F R R ▷ R'),
        ← Category.assoc ((Functor.OplaxMonoidal.δ F R R ▷ R') ≫ (α_ R' R' R').hom),
        Category.assoc (Functor.OplaxMonoidal.δ F R R ▷ R'), hass]
      simp only [R', Category.assoc]
    have hR : Functor.LaxMonoidal.μ F R R ≫ F.map (m ≫ δ) ≫ Functor.OplaxMonoidal.δ F R R =
        m' ≫ δ' := by
      simp only [hδ', hm', F.map_comp, Category.assoc]
    rw [hL, hR]
    exact hfrob
  · intro V T a b hab
    have hab' : F.map a ≫ Functor.OplaxMonoidal.δ F V R ≠
        F.map b ≫ Functor.OplaxMonoidal.δ F V R := by
      intro heq
      apply hab
      apply F.map_injective
      have := congrArg (· ≫ Functor.LaxMonoidal.μ F V R) heq
      simpa only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id] using this
    obtain ⟨π', hπ', hne⟩ := hsep (F.obj V) (F.obj T) _ _ hab'
    set π : V ⊗ R ⟶ R := F.preimage (Functor.OplaxMonoidal.δ F V R ≫ π')
    have hπ_eq : π' = Functor.LaxMonoidal.μ F V R ≫ F.map π := by
      simp only [π, F.map_preimage, Functor.Monoidal.μ_δ_assoc]
    refine ⟨π, ?_, ?_⟩
    · apply F.map_injective
      have hcancel : ∀ x y : F.obj ((V ⊗ R) ⊗ R) ⟶ F.obj R,
          (Functor.LaxMonoidal.μ F V R ▷ R') ≫ Functor.LaxMonoidal.μ F (V ⊗ R) R ≫ x =
          (Functor.LaxMonoidal.μ F V R ▷ R') ≫ Functor.LaxMonoidal.μ F (V ⊗ R) R ≫ y →
          x = y := fun x y hxy => by
        have h1 := congrArg ((Functor.OplaxMonoidal.δ F V R ▷ R') ≫ ·) hxy
        simp only [Functor.Monoidal.whiskerRight_δ_μ_assoc] at h1
        have h2 := congrArg (Functor.OplaxMonoidal.δ F (V ⊗ R) R ≫ ·) h1
        simpa only [Functor.Monoidal.δ_μ_assoc] using h2
      apply hcancel
      have hL : (Functor.LaxMonoidal.μ F V R ▷ R') ≫ Functor.LaxMonoidal.μ F (V ⊗ R) R ≫
          F.map ((α_ V R R).hom ≫ (𝟙 V ⊗ₘ m) ≫ π) =
          (α_ (F.obj V) R' R').hom ≫ (𝟙 (F.obj V) ⊗ₘ m') ≫ π' := by
        simp only [hπ_eq, hm', F.map_comp, id_tensorHom,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [Functor.LaxMonoidal.associativity_assoc,
          ← Functor.LaxMonoidal.μ_natural_right_assoc]
      have hR : (Functor.LaxMonoidal.μ F V R ▷ R') ≫ Functor.LaxMonoidal.μ F (V ⊗ R) R ≫
          F.map ((π ⊗ₘ 𝟙 R) ≫ m) = (π' ⊗ₘ 𝟙 R') ≫ m' := by
        simp only [hπ_eq, hm', F.map_comp, tensorHom_id, comp_whiskerRight, Category.assoc]
        rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
      rw [hL, hR]
      exact hπ'
    · intro heq
      apply hne
      simpa only [F.map_comp, π, F.map_preimage, Category.assoc] using congrArg F.map heq

lemma hasDiscreteRegularObject_iff_of_equiv (C D : SymMonoidalDaggerCat.{u})
    (h : Nonempty (SymMonoidalDaggerEquiv C D)) :
    HasDiscreteRegularObject C ↔ HasDiscreteRegularObject D :=
  let ⟨e⟩ := h
  ⟨HasDiscreteRegularObject.map e, HasDiscreteRegularObject.comap e⟩

/-! ### Helper lemmas on `UnitaryRep G` and completed Hilbert tensor products -/

section RepHelpers

lemma intertwiner_ext {G : Type u} [Group G] [TopologicalSpace G]
    {V W : UnitaryRep.{u} G} {f g : V ⟶ W} (h : ∀ v, f.hom v = g.hom v) : f = g := by
  have hh : f.hom = g.hom := ContinuousLinearMap.ext h
  exact match f, g, hh with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[simp]
lemma intertwiner_id_hom {G : Type u} [Group G] [TopologicalSpace G] (V : UnitaryRep.{u} G) :
    Intertwiner.hom (𝟙 V) = ContinuousLinearMap.id ℂ V.Space := rfl

@[simp]
lemma intertwiner_comp_hom {G : Type u} [Group G] [TopologicalSpace G]
    {U V W : UnitaryRep.{u} G} (f : U ⟶ V) (g : V ⟶ W) :
    Intertwiner.hom (f ≫ g) = g.hom.comp f.hom := rfl

@[simp]
lemma repCat_dagger_hom {G : Type u} [Group G] [TopologicalSpace G]
    {V W : UnitaryRep.{u} G} (f : V ⟶ W) :
    Intertwiner.hom ((repCat G).dagger f) = ContinuousLinearMap.adjoint f.hom := rfl

@[simp]
lemma ctmul_inner {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e₁ e₂ : E) (f₁ f₂ : F) :
    ⟪ctmul e₁ f₁, ctmul e₂ f₂⟫ = ⟪e₁, e₂⟫ * ⟪f₁, f₂⟫ :=
  Completion.inner_coe (e₁ ⊗ₜ[ℂ] f₁) (e₂ ⊗ₜ[ℂ] f₂)

@[simp]
lemma ctmul_norm {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E) (f : F) :
    ‖ctmul e f‖ = ‖e‖ * ‖f‖ :=
  (Completion.norm_coe (e ⊗ₜ[ℂ] f)).trans (TensorProduct.norm_tmul e f)

lemma ctmul_smul_left {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (c : ℂ) (e : E) (f : F) :
    ctmul (c • e) f = c • ctmul e f := by
  change toComplCLM (E ⊗[ℂ] F) ((c • e) ⊗ₜ[ℂ] f) = c • toComplCLM (E ⊗[ℂ] F) (e ⊗ₜ[ℂ] f)
  rw [← TensorProduct.smul_tmul', map_smul]

lemma ctmul_smul_right {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (c : ℂ) (e : E) (f : F) :
    ctmul e (c • f) = c • ctmul e f := by
  change toComplCLM (E ⊗[ℂ] F) (e ⊗ₜ[ℂ] (c • f)) = c • toComplCLM (E ⊗[ℂ] F) (e ⊗ₜ[ℂ] f)
  rw [TensorProduct.tmul_smul, map_smul]

lemma ctmul_sub_left {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e₁ e₂ : E) (f : F) :
    ctmul (e₁ - e₂) f = ctmul e₁ f - ctmul e₂ f := by
  change toComplCLM (E ⊗[ℂ] F) ((e₁ - e₂) ⊗ₜ[ℂ] f) =
    toComplCLM (E ⊗[ℂ] F) (e₁ ⊗ₜ[ℂ] f) - toComplCLM (E ⊗[ℂ] F) (e₂ ⊗ₜ[ℂ] f)
  rw [TensorProduct.sub_tmul, map_sub]

lemma compl_tensor_ext {E F : Type u} {K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    {φ ψ : Completion (E ⊗[ℂ] F) →L[ℂ] K}
    (h : ∀ (e : E) (f : F), φ (ctmul e f) = ψ (ctmul e f)) : φ = ψ := by
  ext u
  refine Completion.induction_on u (isClosed_eq φ.continuous ψ.continuous) fun t => ?_
  refine TensorProduct.induction_on t ((map_zero φ).trans (map_zero ψ).symm) h
    fun p q hp hq => ?_
  rw [Completion.coe_add, map_add, map_add, hp, hq]

lemma compl_tensor_eq_of_inner {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {u v : Completion (E ⊗[ℂ] F)}
    (h : ∀ (e : E) (f : F), ⟪ctmul e f, u⟫ = ⟪ctmul e f, v⟫) : u = v := by
  refine ext_inner_left ℂ fun w => ?_
  refine Completion.induction_on w
    (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
      (continuous_inner.comp (continuous_id.prodMk continuous_const))) fun t => ?_
  refine TensorProduct.induction_on t ((inner_zero_left u).trans (inner_zero_left v).symm) h
    fun p q hp hq => ?_
  rw [Completion.coe_add, inner_add_left, inner_add_left, hp, hq]

@[simp]
lemma repTensor_ρ_ctmul {G : Type u} [Group G] [TopologicalSpace G]
    (V W : UnitaryRep.{u} G) (g : G) (v : V.Space) (w : W.Space) :
    (V ⊗ W).ρ g (ctmul v w) = ctmul (V.ρ g v) (W.ρ g w) :=
  ContinuousLinearMap.extend_eq _
    (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (v ⊗ₜ[ℂ] w)

@[simp]
lemma repTensorHom_ctmul {G : Type u} [Group G] [TopologicalSpace G]
    {V₁ W₁ V₂ W₂ : UnitaryRep.{u} G} (f₁ : V₁ ⟶ W₁) (f₂ : V₂ ⟶ W₂)
    (v₁ : V₁.Space) (v₂ : V₂.Space) :
    Intertwiner.hom (f₁ ⊗ₘ f₂) (ctmul v₁ v₂) = ctmul (f₁.hom v₁) (f₂.hom v₂) :=
  ContinuousLinearMap.extend_eq _
    (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _)
    (v₁ ⊗ₜ[ℂ] v₂)

@[simp]
lemma repAssociator_hom_ctmul {G : Type u} [Group G] [TopologicalSpace G]
    (X Y Z : UnitaryRep.{u} G) (x : X.Space) (y : Y.Space) (z : Z.Space) :
    Intertwiner.hom (α_ X Y Z).hom (ctmul (ctmul x y) z) = ctmul x (ctmul y z) :=
  (repAssociatorPack X Y Z).2 x y z

@[simp]
lemma repBraiding_hom_ctmul {G : Type u} [Group G] [TopologicalSpace G]
    (X Y : UnitaryRep.{u} G) (x : X.Space) (y : Y.Space) :
    Intertwiner.hom (β_ X Y).hom (ctmul x y) = ctmul y x :=
  ContinuousLinearMap.extend_eq _
    (e := toComplCLM _) Completion.denseRange_coe (Completion.isUniformInducing_coe _) (x ⊗ₜ[ℂ] y)

end RepHelpers

/-! ### Part B: If `G` is discrete, then `Rep(G)` satisfies `HasDiscreteRegularObject` -/

section DiscreteToProperty

noncomputable def ell2Basis (G : Type u) [DecidableEq G] (g : G) : lp (fun _ : G => ℂ) 2 :=
  lp.single 2 g (1 : ℂ)

lemma ell2Basis_orthonormal (G : Type u) [DecidableEq G] :
    Orthonormal ℂ (ell2Basis G) := by
  rw [orthonormal_iff_ite]
  intro g h
  simp only [ell2Basis, lp.inner_single_left, lp.coeFn_single, Pi.single_apply]
  split_ifs <;> simp

lemma ell2_hasSum_basis {G : Type u} [DecidableEq G] (f : lp (fun _ : G => ℂ) 2) :
    HasSum (fun g : G => f g • ell2Basis G g) f := by
  have h := lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
  refine h.congr_fun fun g => ?_
  simp only [ell2Basis, ← lp.single_smul, smul_eq_mul, mul_one]

lemma ell2_ext {G : Type u} [DecidableEq G] {K : Type u}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    {φ ψ : lp (fun _ : G => ℂ) 2 →L[ℂ] K}
    (h : ∀ g : G, φ (ell2Basis G g) = ψ (ell2Basis G g)) : φ = ψ := by
  ext f
  have hsum := ell2_hasSum_basis f
  exact ((hsum.mapL φ).congr_fun fun g => by simp [map_smul, h g]).unique (hsum.mapL ψ)

/-- Linear isometric left translation on `ℓ²(G)`. -/
noncomputable def ell2LeftAct (G : Type u) [Group G] (g : G) :
    lp (fun _ : G => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : G => ℂ) 2 :=
  have hmem : ∀ (k : G) (f : lp (fun _ : G => ℂ) 2),
      Memℓp (fun x : G => f (k⁻¹ * x)) 2 := fun k f =>
    memℓp_gen <| (Equiv.mulLeft k⁻¹).summable_iff.mpr <|
      (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  let shift (k : G) (f : lp (fun _ : G => ℂ) 2) : lp (fun _ : G => ℂ) 2 :=
    ⟨fun x => f (k⁻¹ * x), hmem k f⟩
  have hnorm : ∀ (k : G) (f : lp (fun _ : G => ℂ) 2), ‖shift k f‖ = ‖f‖ := fun k f => by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    congr 1
    exact Equiv.tsum_eq (Equiv.mulLeft k⁻¹) (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal)
  { toFun := shift g
    invFun := shift g⁻¹
    left_inv := fun f => by ext x; simp [shift]
    right_inv := fun f => by ext x; simp [shift]
    map_add' := fun f₁ f₂ => by ext x; rfl
    map_smul' := fun c f => by ext x; rfl
    norm_map' := hnorm g }

lemma ell2LeftAct_basis {G : Type u} [Group G] [DecidableEq G] (g h : G) :
    ell2LeftAct G g (ell2Basis G h) = ell2Basis G (g * h) := by
  ext x
  simp only [ell2LeftAct, ell2Basis, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_single, Pi.single_apply, inv_mul_eq_iff_eq_mul]

/-- The left regular representation `ℓ²(G)` of a discrete group `G`. -/
noncomputable def discreteRegRep (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : UnitaryRep.{u} G where
  Space := lp (fun _ : G => ℂ) 2
  ρ :=
    { toFun := ell2LeftAct G
      map_one' := by ext f x; simp [ell2LeftAct]
      map_mul' := fun g h => by ext f x; simp [ell2LeftAct, mul_assoc] }
  continuous_act _ := continuous_of_discreteTopology

/-- Given an orthonormal family `w : G → H` indexed by `G`, the induced linear isometry
`ℓ²(G) →ₗᵢ[ℂ] H` sending `ell2Basis G g ↦ w g`. -/
noncomputable def ell2IsoOfOrthonormal {G : Type u} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {w : G → H} (hw : Orthonormal ℂ w) : lp (fun _ : G => ℂ) 2 →ₗᵢ[ℂ] H :=
  (hw.orthogonalFamily.linearIsometry (G := fun _ : G => ℂ))

lemma ell2IsoOfOrthonormal_basis {G : Type u} [DecidableEq G] {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {w : G → H} (hw : Orthonormal ℂ w) (g : G) :
    ell2IsoOfOrthonormal hw (ell2Basis G g) = w g := by
  simp [ell2IsoOfOrthonormal, ell2Basis,
    hw.orthogonalFamily.linearIsometry_apply_single (i := g) (1 : ℂ)]

lemma hasDiscreteRegularObject_of_discrete (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : HasDiscreteRegularObject (repCat G) := by
  classical
  let R : UnitaryRep.{u} G := discreteRegRep G
  let e : G → R.Space := ell2Basis G
  have he : Orthonormal ℂ e := ell2Basis_orthonormal G
  have hdiag : Orthonormal ℂ (fun g : G => (ctmul (e g) (e g) : (R ⊗ R).Space)) := by
    rw [orthonormal_iff_ite]
    intro g h
    rw [ctmul_inner]
    by_cases hgh : g = h
    · subst hgh; simp [inner_self_eq_norm_sq_to_K, he.1 g]
    · simp [orthonormal_iff_ite.mp he, hgh]
  let δL : R.Space →L[ℂ] (R ⊗ R).Space := (ell2IsoOfOrthonormal hdiag).toContinuousLinearMap
  have hδ_e : ∀ g : G, δL (e g) = ctmul (e g) (e g) := ell2IsoOfOrthonormal_basis hdiag
  let δ : R ⟶ R ⊗ R :=
    { hom := δL
      equivariant := fun k =>
        let φ : lp (fun _ : G => ℂ) 2 →L[ℂ] (R ⊗ R).Space :=
          δL.comp (ell2LeftAct G k).toLinearIsometry.toContinuousLinearMap
        let ψ : lp (fun _ : G => ℂ) 2 →L[ℂ] (R ⊗ R).Space :=
          ((R ⊗ R).ρ k).toLinearIsometry.toContinuousLinearMap.comp δL
        DFunLike.congr_fun <| ell2_ext (φ := φ) (ψ := ψ) fun g => by
          change δL (ell2LeftAct G k (e g)) = (R ⊗ R).ρ k (δL (e g))
          rw [ell2LeftAct_basis, hδ_e, hδ_e, repTensor_ρ_ctmul]
          exact congrArg₂ ctmul (ell2LeftAct_basis k g).symm (ell2LeftAct_basis k g).symm }
  let m : R ⊗ R ⟶ R := repDagger δ
  have hm_e : ∀ g h : G, m.hom (ctmul (e g) (e h)) = if g = h then e g else 0 := fun g h => by
    have hbasis : ∀ k : G, ⟪e k, m.hom (ctmul (e g) (e h))⟫ =
        ⟪e k, if g = h then e g else 0⟫ := fun k => by
      rw [show m.hom = ContinuousLinearMap.adjoint δL from rfl,
        ContinuousLinearMap.adjoint_inner_right, hδ_e, ctmul_inner]
      by_cases hgh : g = h
      · subst hgh
        by_cases hkg : k = g
        · subst hkg; simp [inner_self_eq_norm_sq_to_K, he.1 k]
        · simp [orthonormal_iff_ite.mp he, hkg]
      · by_cases hkg : k = g
        · subst hkg; simp [orthonormal_iff_ite.mp he, hgh]
        · simp [orthonormal_iff_ite.mp he, hkg, hgh]
    refine lp.ext (funext fun k => ?_)
    let x1 : lp (fun _ : G => ℂ) 2 := m.hom (ctmul (e g) (e h))
    let x2 : lp (fun _ : G => ℂ) 2 := if g = h then e g else 0
    have hL : ⟪lp.single 2 k (1 : ℂ), x1⟫ = x1 k := by
      rw [lp.inner_single_left]; simp
    have hR : ⟪lp.single 2 k (1 : ℂ), x2⟫ = x2 k := by
      rw [lp.inner_single_left]; simp
    exact hL.symm.trans ((hbasis k).trans hR)
  refine ⟨R, δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsub
    have h01 : (𝟙 R : R ⟶ R) = (⟨0, fun _ _ => by simp⟩ : R ⟶ R) := @Subsingleton.elim _ hsub _ _
    have := congrArg (fun f : R ⟶ R => ‖f.hom (e 1)‖) h01
    simp [he.1 1] at this
  · refine intertwiner_ext (DFunLike.congr_fun <|
      ell2_ext (φ := m.hom.comp δL) (ψ := ContinuousLinearMap.id ℂ R.Space) fun g => ?_)
    change m.hom (δL (e g)) = e g
    simp [hδ_e, hm_e]
  · refine intertwiner_ext (DFunLike.congr_fun <|
      ell2_ext (φ := (α_ R R R).hom.hom.comp ((δ ⊗ₘ 𝟙 R).hom.comp δL))
        (ψ := (𝟙 R ⊗ₘ δ).hom.comp δL) fun g => ?_)
    change (α_ R R R).hom.hom ((δ ⊗ₘ 𝟙 R).hom (δL (e g))) = (𝟙 R ⊗ₘ δ).hom (δL (e g))
    rw [hδ_e, repTensorHom_ctmul, repTensorHom_ctmul, intertwiner_id_hom,
      ContinuousLinearMap.id_apply]
    change (α_ R R R).hom.hom (ctmul (δL (e g)) (e g)) = ctmul (e g) (δL (e g))
    rw [hδ_e, repAssociator_hom_ctmul]
  · refine intertwiner_ext (DFunLike.congr_fun <|
      ell2_ext (φ := (β_ R R).hom.hom.comp δL) (ψ := δL) fun g => ?_)
    change (β_ R R).hom.hom (δL (e g)) = δL (e g)
    rw [hδ_e, repBraiding_hom_ctmul]
  · let LHS : Completion (R.Space ⊗[ℂ] R.Space) →L[ℂ] (R ⊗ R).Space :=
      ((δ ⊗ₘ 𝟙 R) ≫ (α_ R R R).hom ≫ (𝟙 R ⊗ₘ m)).hom
    let RHS : Completion (R.Space ⊗[ℂ] R.Space) →L[ℂ] (R ⊗ R).Space := (m ≫ δ).hom
    refine intertwiner_ext (DFunLike.congr_fun <|
      compl_tensor_ext (E := R.Space) (F := R.Space) (K := (R ⊗ R).Space)
        (φ := LHS) (ψ := RHS) fun f₁ f₂ => ?_)
    have hfix : ∀ g h : G, LHS (ctmul (e g) (e h)) = RHS (ctmul (e g) (e h)) := fun g h => by
      change (𝟙 R ⊗ₘ m).hom ((α_ R R R).hom.hom ((δ ⊗ₘ 𝟙 R).hom (ctmul (e g) (e h)))) =
        δL (m.hom (ctmul (e g) (e h)))
      rw [repTensorHom_ctmul, intertwiner_id_hom, ContinuousLinearMap.id_apply]
      change (𝟙 R ⊗ₘ m).hom ((α_ R R R).hom.hom (ctmul (δL (e g)) (e h))) =
        δL (m.hom (ctmul (e g) (e h)))
      rw [hδ_e, repAssociator_hom_ctmul, repTensorHom_ctmul, intertwiner_id_hom,
        ContinuousLinearMap.id_apply, hm_e]
      by_cases hgh : g = h
      · simp [hδ_e, hgh]
      · simp only [hgh, ↓reduceIte, map_zero]
        exact (congrArg (ctmul (e g)) (zero_smul ℂ (0 : R.Space)).symm).trans
          ((ctmul_smul_right (0 : ℂ) (e g) (0 : R.Space)).trans (zero_smul ℂ _))
    have hstep : ∀ g : G, LHS (ctmul (e g) f₂) = RHS (ctmul (e g) f₂) := fun g => by
      let tg : R.Space →L[ℂ] (R ⊗ R).Space :=
        (toComplCLM (R.Space ⊗[ℂ] R.Space)).comp (tmulCLM R.Space R.Space (e g))
      exact DFunLike.congr_fun (ell2_ext (φ := LHS.comp tg) (ψ := RHS.comp tg) (hfix g)) f₂
    let tf₂ : R.Space →L[ℂ] (R ⊗ R).Space :=
      (toComplCLM (R.Space ⊗[ℂ] R.Space)).comp ((tmulCLM R.Space R.Space).flip f₂)
    exact DFunLike.congr_fun (ell2_ext (φ := LHS.comp tf₂) (ψ := RHS.comp tf₂) hstep) f₁
  · intro (V : UnitaryRep.{u} G) (T : UnitaryRep.{u} G) (a : T ⟶ V ⊗ R) (b : T ⟶ V ⊗ R) hab
    have hne_pt : ∃ t : T.Space, a.hom t ≠ b.hom t := by
      by_contra hall
      exact hab (intertwiner_ext fun t => not_ne_iff.mp fun hne => hall ⟨t, hne⟩)
    rcases hne_pt with ⟨t, ht⟩
    set z : (V ⊗ R).Space := a.hom t - b.hom t
    have hz : z ≠ 0 := sub_ne_zero.mpr ht
    have hex : ∃ (v₀ : V.Space) (g₀ : G), ⟪ctmul v₀ (e g₀), z⟫ ≠ 0 := by
      by_contra hall
      apply hz
      refine compl_tensor_eq_of_inner fun (v : V.Space) (f : lp (fun _ : G => ℂ) 2) => ?_
      rw [inner_zero_right]
      have hsum : HasSum (fun g : G => f g • e g) f := ell2_hasSum_basis f
      let φ : R.Space →L[ℂ] ℂ :=
        (innerSL ℂ z).comp ((toComplCLM (V.Space ⊗[ℂ] R.Space)).comp (tmulCLM V.Space R.Space v))
      have hmap : HasSum (fun g : G => φ (f g • e g)) (φ f) := hsum.mapL φ
      have hfn : (fun g : G => φ (f g • e g)) = fun g : G => f g * ⟪z, ctmul v (e g)⟫ :=
        funext fun g => by
          rw [map_smul, smul_eq_mul]
          rfl
      rw [hfn] at hmap
      have hv0 : ∀ g : G, ⟪z, ctmul v (e g)⟫ = 0 := fun g =>
        (inner_conj_symm z (ctmul v (e g))).symm.trans
          ((congrArg (starRingEnd ℂ) (not_ne_iff.mp fun hne => hall ⟨v, g, hne⟩)).trans
            (map_zero (starRingEnd ℂ)))
      have hz0 : φ f = 0 := by
        have hts : (∑' g : G, f g * ⟪z, ctmul v (e g)⟫) = φ f := hmap.tsum_eq
        simpa only [hv0, mul_zero, tsum_zero] using hts.symm
      let fr : R.Space := f
      exact (inner_conj_symm (ctmul v fr) z).symm.trans
        ((congrArg (starRingEnd ℂ) hz0).trans (map_zero (starRingEnd ℂ)))
    rcases hex with ⟨v₀, g₀, hvg₀⟩
    have hv₀ : v₀ ≠ 0 := by
      rintro rfl
      apply hvg₀
      have : (ctmul (0 : V.Space) (e g₀) : (V ⊗ R).Space) = 0 := by
        change toComplCLM _ ((0 : V.Space) ⊗ₜ[ℂ] e g₀) = 0
        simp
      simp [this]
    let ξ₀ : V.Space := (V.ρ g₀).symm v₀
    have hξ₀_norm : ‖ξ₀‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 => hv₀ ((V.ρ g₀).symm.injective (h0.trans (map_zero _).symm))
    let ξ : V.Space := ((‖ξ₀‖ : ℂ)⁻¹) • ξ₀
    have hξ : ‖ξ‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ hξ₀_norm]
    let w : G → (V ⊗ R).Space := fun g => ctmul (V.ρ g ξ) (e g)
    have hw : Orthonormal ℂ w := by
      rw [orthonormal_iff_ite]
      intro g h
      change ⟪ctmul (V.ρ g ξ) (e g), ctmul (V.ρ h ξ) (e h)⟫ = if g = h then 1 else 0
      rw [ctmul_inner, orthonormal_iff_ite.mp he g h]
      by_cases hgh : g = h
      · subst hgh
        simp [inner_self_eq_norm_sq_to_K, hξ]
      · simp [hgh]
    let ιL : R.Space →L[ℂ] (V ⊗ R).Space := (ell2IsoOfOrthonormal hw).toContinuousLinearMap
    have hι_e : ∀ g : G, ιL (e g) = ctmul (V.ρ g ξ) (e g) := ell2IsoOfOrthonormal_basis hw
    let ι : R ⟶ V ⊗ R :=
      { hom := ιL
        equivariant := fun k =>
          let φ : lp (fun _ : G => ℂ) 2 →L[ℂ] (V ⊗ R).Space :=
            ιL.comp (ell2LeftAct G k).toLinearIsometry.toContinuousLinearMap
          let ψ : lp (fun _ : G => ℂ) 2 →L[ℂ] (V ⊗ R).Space :=
            ((V ⊗ R).ρ k).toLinearIsometry.toContinuousLinearMap.comp ιL
          DFunLike.congr_fun <| ell2_ext (φ := φ) (ψ := ψ) fun g => by
            change ιL (ell2LeftAct G k (e g)) = ((V ⊗ R).ρ k) (ιL (e g))
            rw [ell2LeftAct_basis, hι_e, hι_e, repTensor_ρ_ctmul, map_mul]
            exact congrArg (ctmul _) (ell2LeftAct_basis k g).symm }
    have hcomod : δ ≫ (ι ⊗ₘ 𝟙 R) ≫ (α_ V R R).hom = ι ≫ (𝟙 V ⊗ₘ δ) := by
      refine intertwiner_ext (DFunLike.congr_fun <|
        ell2_ext (φ := (α_ V R R).hom.hom.comp ((ι ⊗ₘ 𝟙 R).hom.comp δL))
          (ψ := (𝟙 V ⊗ₘ δ).hom.comp ιL) fun g => ?_)
      change (α_ V R R).hom.hom ((ι ⊗ₘ 𝟙 R).hom (δL (e g))) = (𝟙 V ⊗ₘ δ).hom (ιL (e g))
      rw [hδ_e, hι_e, repTensorHom_ctmul, repTensorHom_ctmul, intertwiner_id_hom,
        intertwiner_id_hom, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
      change (α_ V R R).hom.hom (ctmul (ιL (e g)) (e g)) = ctmul (V.ρ g ξ) (δL (e g))
      rw [hι_e, hδ_e, repAssociator_hom_ctmul]
    let π : V ⊗ R ⟶ R := repDagger ι
    refine ⟨π, ?_, ?_⟩
    · exact rightModule_of_comodule (C := repCat G) δ ι hcomod
    · intro heq
      have hπz : π.hom z = 0 := by
        simp only [z, map_sub]
        exact sub_eq_zero.mpr (congrArg (fun k : T ⟶ R => k.hom t) heq)
      have hinner : ⟪e g₀, π.hom z⟫ = 0 := by simp [hπz]
      rw [show π.hom = ContinuousLinearMap.adjoint ιL from rfl,
        ContinuousLinearMap.adjoint_inner_right, hι_e] at hinner
      have hρξ : V.ρ g₀ ξ = ((‖ξ₀‖ : ℂ)⁻¹) • v₀ := by
        simp [ξ, ξ₀, map_smul]
      rw [hρξ, ctmul_smul_left, inner_smul_left] at hinner
      rcases mul_eq_zero.mp hinner with h0 | h0
      · have : (‖ξ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ₀_norm
        exact (inv_ne_zero this) (star_eq_zero.mp h0)
      · exact hvg₀ h0

end DiscreteToProperty

/-! ### Part C: If `Rep(G)` satisfies `HasDiscreteRegularObject`, then `G` is discrete -/

section PropertyToDiscrete

/-- Existence of a group-like unit vector `e₀` for any nonzero special cocommutative Frobenius
`†`-coalgebra in `Rep(G)`. -/
lemma exists_grouplike_unit {G : Type u} [Group G] [TopologicalSpace G]
    (R : UnitaryRep.{u} G) (δ : R ⟶ R ⊗ R)
    (h : IsDiscreteRegularData (repCat G) R δ) :
    ∃ e₀ : R.Space, ‖e₀‖ = 1 ∧ δ.hom e₀ = ctmul e₀ e₀ ∧
      ∀ w : R.Space, ((repCat G).dagger δ).hom (ctmul e₀ w) = ⟪e₀, w⟫ • e₀ := by
  let m : R ⊗ R ⟶ R := (repCat G).dagger δ
  have hm_comm : (β_ R R).hom ≫ m = m := h.mul_comm
  have hm_assoc : (α_ R R R).hom ≫ (𝟙 R ⊗ₘ m) ≫ m = (m ⊗ₘ 𝟙 R) ≫ m := h.mul_assoc
  rcases h with ⟨hns, hspec, _, hcocm, hfrob, _⟩
  have hm_adj : ContinuousLinearMap.adjoint m.hom = δ.hom :=
    ContinuousLinearMap.adjoint_adjoint δ.hom
  have hδ_iso : ∀ x : R.Space, ‖δ.hom x‖ = ‖x‖ := fun x => by
    have hx : m.hom (δ.hom x) = x := congrArg (fun k : R ⟶ R => k.hom x) hspec
    have h1 : ⟪δ.hom x, δ.hom x⟫ = ⟪x, x⟫ := by
      rw [show m.hom = ContinuousLinearMap.adjoint δ.hom from rfl] at hx
      rw [← ContinuousLinearMap.adjoint_inner_right, hx]
    have h2 : (‖δ.hom x‖ : ℝ) ^ 2 = ‖x‖ ^ 2 := by
      exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (δ.hom x)).symm.trans
        (h1.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  -- Left multiplication operator `L x y = m (x ⊗ y)`
  let L : R.Space → R.Space →L[ℂ] R.Space := fun x =>
    m.hom.comp ((toComplCLM (R.Space ⊗[ℂ] R.Space)).comp (tmulCLM R.Space R.Space x))
  have hL : ∀ x y : R.Space, L x y = m.hom (ctmul x y) := fun _ _ => rfl
  -- Commutativity of `m`: `L x y = L y x`
  have hL_comm : ∀ x y : R.Space, L x y = L y x := fun x y => by
    have h1 := congrArg (fun k : R ⊗ R ⟶ R => k.hom (ctmul y x)) hm_comm
    change m.hom ((β_ R R).hom.hom (ctmul y x)) = m.hom (ctmul y x) at h1
    rwa [repBraiding_hom_ctmul] at h1
  -- Associativity of `m`: `L x (L y z) = L (L x y) z`
  have hL_mul : ∀ x y : R.Space, (L x).comp (L y) = (L y).comp (L x) := fun x y => by
    ext z
    have h1 := congrArg (fun k : (R ⊗ R) ⊗ R ⟶ R => k.hom (ctmul (ctmul x z) y)) hm_assoc
    change m.hom ((𝟙 R ⊗ₘ m).hom ((α_ R R R).hom.hom (ctmul (ctmul x z) y))) =
      m.hom ((m ⊗ₘ 𝟙 R).hom (ctmul (ctmul x z) y)) at h1
    rw [repAssociator_hom_ctmul, repTensorHom_ctmul, repTensorHom_ctmul] at h1
    have h2 : L x (L z y) = L (L x z) y := h1
    change L x (L y z) = L y (L x z)
    rw [hL_comm y z, h2, hL_comm (L x z) y, hL_comm x z]
  -- Adjoint commutation from Frobenius law: `(L x)† ∘ L y = L y ∘ (L x)†`
  have hL_adj_inner : ∀ x v w : R.Space, ⟪w, (L x).adjoint v⟫ = ⟪ctmul x w, δ.hom v⟫ :=
    fun x v w => by
      rw [ContinuousLinearMap.adjoint_inner_right, hL, ← hm_adj,
        ContinuousLinearMap.adjoint_inner_right]
  have hL_adj_comm : ∀ x y : R.Space,
      (L x).adjoint.comp (L y) = (L y).comp (L x).adjoint := fun x y => by
    ext v
    refine ext_inner_left ℂ fun w => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [hL_adj_inner, hL_comm y v, hL]
    have hf : (𝟙 R ⊗ₘ m).hom ((α_ R R R).hom.hom (ctmul (δ.hom v) y)) =
        δ.hom (m.hom (ctmul v y)) := by
      have h0 := congrArg (fun k : R ⊗ R ⟶ R ⊗ R => k.hom (ctmul v y)) hfrob
      change (𝟙 R ⊗ₘ m).hom ((α_ R R R).hom.hom ((δ ⊗ₘ 𝟙 R).hom (ctmul v y))) =
        δ.hom (m.hom (ctmul v y)) at h0
      rwa [repTensorHom_ctmul] at h0
    rw [← hf]
    let ty : (R ⊗ R).Space →L[ℂ] ((R ⊗ R) ⊗ R).Space :=
      (toComplCLM ((R ⊗ R).Space ⊗[ℂ] R.Space)).comp (tmulCLM (R ⊗ R).Space R.Space |>.flip y)
    let φ : (R ⊗ R).Space →L[ℂ] ℂ :=
      (innerSL ℂ (ctmul x w)).comp
        ((Intertwiner.hom (𝟙 R ⊗ₘ m)).comp ((Intertwiner.hom (α_ R R R).hom).comp ty))
    let ψ : (R ⊗ R).Space →L[ℂ] ℂ := innerSL ℂ (ctmul x ((L y).adjoint w))
    have hφψ : φ = ψ := compl_tensor_ext fun p q => by
      change ⟪ctmul x w, (𝟙 R ⊗ₘ m).hom ((α_ R R R).hom.hom (ctmul (ctmul p q) y))⟫ =
        ⟪ctmul x ((L y).adjoint w), ctmul p q⟫
      rw [repAssociator_hom_ctmul, repTensorHom_ctmul, intertwiner_id_hom,
        ContinuousLinearMap.id_apply, ctmul_inner, ctmul_inner]
      change ⟪x, p⟫ * ⟪w, L q y⟫ = ⟪x, p⟫ * ⟪(L y).adjoint w, q⟫
      rw [hL_comm q y, ContinuousLinearMap.adjoint_inner_left]
    have heval := DFunLike.congr_fun hφψ (δ.hom v)
    change ⟪ctmul x w, (𝟙 R ⊗ₘ m).hom ((α_ R R R).hom.hom (ctmul (δ.hom v) y))⟫ =
      ⟪ctmul x ((L y).adjoint w), δ.hom v⟫ at heval
    calc ⟪ctmul x w, (𝟙 R ⊗ₘ m).hom ((α_ R R R).hom.hom (ctmul (δ.hom v) y))⟫
        = ⟪ctmul x ((L y).adjoint w), δ.hom v⟫ := heval
      _ = ⟪(L y).adjoint w, (L x).adjoint v⟫ := (hL_adj_inner x v ((L y).adjoint w)).symm
      _ = ⟪w, L y ((L x).adjoint v)⟫ := ContinuousLinearMap.adjoint_inner_left (L y) _ w
  -- Normality: `‖(L x)† y‖ = ‖L x y‖`
  have hL_adj_norm : ∀ x y : R.Space, ‖(L x).adjoint y‖ = ‖L x y‖ := fun x y => by
    have h1 : ⟪(L x).adjoint y, (L x).adjoint y⟫ = ⟪L x y, L x y⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
        ← hL_adj_comm x x, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
    have h2 : (‖(L x).adjoint y‖ : ℝ) ^ 2 = ‖L x y‖ ^ 2 := by
      exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((L x).adjoint y)).symm.trans
        (h1.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (L x y)))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  -- Hilbert-Schmidt bound: for any orthonormal family `u : ι → R.Space`, `∑' i, ‖L x (u i)‖² ≤ ‖x‖²`
  obtain ⟨wset, hb, _⟩ := exists_hilbertBasis ℂ R.Space
  have hHS_fin : ∀ {ι : Type u} {u : ι → R.Space} (hu : Orthonormal ℂ u)
      (s : Finset ι) (x : R.Space),
      ∑ i ∈ s, ‖L x (u i)‖ ^ 2 ≤ ‖x‖ ^ 2 := fun {ι} {u} hu s x => by
    classical
    have huv : Orthonormal ℂ (fun p : ι × wset => (ctmul (u p.1) (hb p.2) : (R ⊗ R).Space)) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      rw [ctmul_inner]
      by_cases hi : i₁ = i₂
      · subst hi
        by_cases hj : j₁ = j₂
        · subst hj
          simp [inner_self_eq_norm_sq_to_K, hu.1 i₁, hb.orthonormal.1 j₁]
        · simp [orthonormal_iff_ite.mp hb.orthonormal, hj]
      · simp [orthonormal_iff_ite.mp hu, hi]
    have hterm : ∀ i : ι, HasSum (fun j : wset => ‖⟪hb j, (L (u i)).adjoint x⟫‖ ^ 2)
        (‖L x (u i)‖ ^ 2) := fun i => by
      have hparseval : HasSum (fun j : wset => ‖hb.repr ((L (u i)).adjoint x) j‖ ^ 2)
          (‖(L (u i)).adjoint x‖ ^ 2) := by
        simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          (hb.repr ((L (u i)).adjoint x))
      simp only [HilbertBasis.repr_apply_apply, hL_adj_norm, hL_comm (u i) x] at hparseval
      exact hparseval
    have hsum_s : HasSum (fun j : wset => ∑ i ∈ s, ‖⟪hb j, (L (u i)).adjoint x⟫‖ ^ 2)
        (∑ i ∈ s, ‖L x (u i)‖ ^ 2) := hasSum_sum fun i _ => hterm i
    refine le_of_tendsto' hsum_s fun t => ?_
    rw [Finset.sum_comm]
    calc ∑ i ∈ s, ∑ j ∈ t, ‖⟪hb j, (L (u i)).adjoint x⟫‖ ^ 2
        = ∑ p ∈ s ×ˢ t, ‖⟪ctmul (u p.1) (hb p.2), δ.hom x⟫‖ ^ 2 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hL_adj_inner]
      _ ≤ ‖δ.hom x‖ ^ 2 := huv.sum_inner_products_le (s := s ×ˢ t) (δ.hom x)
      _ = ‖x‖ ^ 2 := by rw [hδ_iso]
  have hHS_summable : ∀ x : R.Space, Summable (fun j : wset => ‖L x (hb j)‖ ^ 2) := fun x =>
    summable_of_sum_le (fun _ => sq_nonneg _) (hHS_fin hb.orthonormal · x)
  -- Compactness of `L x` as operator-norm limit of finite-rank approximations
  have hL_compact : ∀ x : R.Space, IsCompactOperator (L x) := fun x => by
    classical
    let P : Finset wset → (R.Space →L[ℂ] R.Space) := fun s =>
      ∑ j ∈ s, (innerSL ℂ (hb j)).smulRight (L x (hb j))
    have hP_comp : ∀ s : Finset wset, IsCompactOperator (P s) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa [P] using isCompactOperator_zero
      | @insert j s hj ih =>
        rw [show P (insert j s) = (innerSL ℂ (hb j)).smulRight (L x (hb j)) + P s by
          simp [P, Finset.sum_insert hj]]
        have hφ_comp : IsCompactOperator (innerSL ℂ (hb j)) := by
          refine (isCompactOperator_iff_isCompact_closure_image_ball
            (innerSL ℂ (hb j)).toLinearMap one_pos).mpr
            (IsCompact.of_isClosed_subset
              (isCompact_closedBall (0 : ℂ) ‖innerSL ℂ (hb j)‖) isClosed_closure
              (closure_minimal ?_ Metric.isClosed_closedBall))
          rintro _ ⟨y, hy, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have hy1 : ‖y‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
          exact ((innerSL ℂ (hb j)).le_opNorm y).trans
            (mul_le_of_le_one_right (norm_nonneg _) hy1)
        have hrk1 : IsCompactOperator ((innerSL ℂ (hb j)).smulRight (L x (hb j))) :=
          hφ_comp.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (L x (hb j)))
        exact hrk1.add ih
    have htend : Filter.Tendsto P Filter.atTop (nhds (L x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hts : Filter.Tendsto (fun s : Finset wset => ∑ j ∈ s, ‖L x (hb j)‖ ^ 2)
          Filter.atTop (nhds (∑' j : wset, ‖L x (hb j)‖ ^ 2)) := (hHS_summable x).hasSum
      rw [Metric.tendsto_atTop] at hts
      obtain ⟨s₀, hs₀⟩ := hts ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
      refine ⟨s₀, fun s hs => ?_⟩
      rw [dist_eq_norm]
      have htail : ∀ t : Finset wset, Disjoint t s →
          ∑ j ∈ t, ‖L x (hb j)‖ ^ 2 ≤ (ε / 2) ^ 2 := fun t hts_disj => by
        have h1 := hs₀ (s ∪ t) (hs.trans Finset.subset_union_left)
        have h2 : ∑ j ∈ s ∪ t, ‖L x (hb j)‖ ^ 2 ≤ ∑' j : wset, ‖L x (hb j)‖ ^ 2 :=
          (hHS_summable x).sum_le_tsum (s ∪ t) fun _ _ => sq_nonneg _
        have h3 := hs₀ s hs
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
          ((hHS_summable x).sum_le_tsum s fun _ _ => sq_nonneg _))] at h3
        rw [Finset.sum_union hts_disj.symm] at h2
        linarith
      have hop : ‖P s - L x‖ ≤ ε / 2 := by
        rw [← norm_neg, neg_sub]
        refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt (half_pos hε)) fun y => ?_
        have hy_sum : HasSum (fun j : wset => ⟪hb j, y⟫ • L x (hb j)) (L x y) := by
          simpa [HilbertBasis.repr_apply_apply, map_smul] using (hb.hasSum_repr y).mapL (L x)
        have hdiff_tend : Filter.Tendsto
            (fun u : Finset wset => ‖∑ j ∈ u \ s, ⟪hb j, y⟫ • L x (hb j)‖)
            Filter.atTop (nhds ‖(L x - P s) y‖) := by
          have hsub_t : Filter.Tendsto
              (fun u : Finset wset => (∑ j ∈ u, ⟪hb j, y⟫ • L x (hb j)) - P s y)
              Filter.atTop (nhds (L x y - P s y)) := hy_sum.sub_const (P s y)
          refine (continuous_norm.continuousAt.tendsto.comp hsub_t).congr' ?_
          filter_upwards [Filter.eventually_ge_atTop s] with u hu
          simp only [Function.comp_apply, P, sum_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          rw [← Finset.sum_sdiff hu, add_sub_cancel_right]
        refine le_of_tendsto hdiff_tend ?_
        filter_upwards with u
        have hcs : (∑ j ∈ u \ s, ‖⟪hb j, y⟫‖ * ‖L x (hb j)‖) ^ 2 ≤
            (∑ j ∈ u \ s, ‖⟪hb j, y⟫‖ ^ 2) * (∑ j ∈ u \ s, ‖L x (hb j)‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq (u \ s) _ _
        have hbd1 : ∑ j ∈ u \ s, ‖⟪hb j, y⟫‖ ^ 2 ≤ ‖y‖ ^ 2 :=
          hb.orthonormal.sum_inner_products_le (s := u \ s) y
        have hbd2 : ∑ j ∈ u \ s, ‖L x (hb j)‖ ^ 2 ≤ (ε / 2) ^ 2 :=
          htail (u \ s) Finset.sdiff_disjoint
        have hsq : (∑ j ∈ u \ s, ‖⟪hb j, y⟫‖ * ‖L x (hb j)‖) ^ 2 ≤ (ε / 2 * ‖y‖) ^ 2 := by
          calc (∑ j ∈ u \ s, ‖⟪hb j, y⟫‖ * ‖L x (hb j)‖) ^ 2
              ≤ (∑ j ∈ u \ s, ‖⟪hb j, y⟫‖ ^ 2) * (∑ j ∈ u \ s, ‖L x (hb j)‖ ^ 2) := hcs
            _ ≤ ‖y‖ ^ 2 * (ε / 2) ^ 2 :=
                mul_le_mul hbd1 hbd2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
            _ = (ε / 2 * ‖y‖) ^ 2 := by ring
        have hlin : ∑ j ∈ u \ s, ‖⟪hb j, y⟫‖ * ‖L x (hb j)‖ ≤ ε / 2 * ‖y‖ :=
          le_of_sq_le_sq hsq (mul_nonneg (le_of_lt (half_pos hε)) (norm_nonneg y))
        exact (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun j _ => by rw [norm_smul]).trans hlin)
      linarith
    exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall hP_comp)
  -- Nonzero `L a`
  have hex_a : ∃ a b : R.Space, L a b ≠ 0 := by
    by_contra hall
    have hm0 : m.hom = 0 := compl_tensor_ext fun a b =>
      not_ne_iff.mp fun hne => hall ⟨a, b, hne⟩
    apply hns
    refine ⟨fun f g => intertwiner_ext fun x => ?_⟩
    have hx : x = 0 := by
      have h0 : m.hom (δ.hom x) = x := congrArg (fun k : R ⟶ R => k.hom x) hspec
      simpa [hm0] using h0.symm
    simp [hx]
  rcases hex_a with ⟨a, b, hab⟩
  -- Positive compact self-adjoint operator `T = (L a)† ∘ L a`
  let T : R.Space →L[ℂ] R.Space := (L a).adjoint.comp (L a)
  have hT_ne : T ≠ 0 := by
    intro h0
    have : ⟪b, T b⟫ = 0 := by simp [h0]
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_zero] at this
    exact hab this
  have hT_comp : IsCompactOperator T := (hL_compact a).clm_comp (L a).adjoint
  have hT_symm : (T : Module.End ℂ R.Space).IsSymmetric := fun u v => by
    change ⟪(L a).adjoint (L a u), v⟫ = ⟪u, (L a).adjoint (L a v)⟫
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hex_eig : ∃ μ : ℂ, μ ≠ 0 ∧ Module.End.HasEigenvalue (T : Module.End ℂ R.Space) μ := by
    by_contra hall
    have hall' : ∀ μ : ℂ, Module.End.HasEigenvalue (T : Module.End ℂ R.Space) μ → μ = 0 :=
      fun μ hμ => by_contra fun hne => hall ⟨μ, hne, hμ⟩
    exact hT_ne ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hT_comp
      hT_symm).mp hall')
  rcases hex_eig with ⟨μ, hμ, hμ_eig⟩
  let E : Submodule ℂ R.Space := Module.End.eigenspace (T : Module.End ℂ R.Space) μ
  have hE_ne : E ≠ ⊥ := hμ_eig
  have hE_mem : ∀ w : R.Space, w ∈ E ↔ T w = μ • w := fun _ => Module.End.mem_eigenspace_iff
  -- `E` is closed and finite-dimensional (by the Hilbert-Schmidt bound)
  have hE_closed : IsClosed (E : Set R.Space) := by
    have heq : (E : Set R.Space) = {w : R.Space | T w = μ • w} := by
      ext w; exact hE_mem w
    rw [heq]
    exact isClosed_eq T.continuous (continuous_const.smul continuous_id)
  have : CompleteSpace E := hE_closed.completeSpace_coe
  have : FiniteDimensional ℂ E := by
    classical
    obtain ⟨κ, hbE, _⟩ := exists_hilbertBasis ℂ E
    have hfin : ∀ s : Finset κ, (s.card : ℝ) * ‖μ‖ ^ 2 ≤ ‖(L a).adjoint‖ ^ 2 * ‖a‖ ^ 2 := fun s => by
      have hu : Orthonormal ℂ (fun k : κ => (hbE k : R.Space)) := by
        rw [orthonormal_iff_ite]
        intro i j
        simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp hbE.orthonormal i j
      calc (s.card : ℝ) * ‖μ‖ ^ 2
          = ∑ k ∈ s, ‖T (hbE k : R.Space)‖ ^ 2 := by
            have h1 : ∀ k : κ, ‖T (hbE k : R.Space)‖ ^ 2 = ‖μ‖ ^ 2 := fun k => by
              rw [(hE_mem _).mp (hbE k).2, norm_smul, show ‖(hbE k : R.Space)‖ = 1 from hu.1 k,
                mul_one]
            simp [h1]
        _ ≤ ∑ k ∈ s, (‖(L a).adjoint‖ ^ 2 * ‖L a (hbE k : R.Space)‖ ^ 2) :=
            Finset.sum_le_sum fun k _ => by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((L a).adjoint.le_opNorm (L a (hbE k : R.Space))) 2
        _ = ‖(L a).adjoint‖ ^ 2 * ∑ k ∈ s, ‖L a (hbE k : R.Space)‖ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ ‖(L a).adjoint‖ ^ 2 * ‖a‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hHS_fin hu s a) (sq_nonneg _)
    have hμ_pos : 0 < ‖μ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hμ)
    let N : ℕ := Nat.floor (‖(L a).adjoint‖ ^ 2 * ‖a‖ ^ 2 / ‖μ‖ ^ 2)
    have hcard : ∀ s : Finset κ, s.card ≤ N := fun s =>
      Nat.le_floor ((le_div_iff₀ hμ_pos).mpr (hfin s))
    have : Finite κ := by
      by_contra hinf
      have : Infinite κ := not_finite_iff_infinite.mp hinf
      let s : Finset κ := (Finset.range (N + 1)).map (Infinite.natEmbedding κ)
      have hs : s.card = N + 1 := by simp [s]
      have hle : N + 1 ≤ N := by rw [← hs]; exact hcard s
      exact Nat.not_succ_le_self N hle
    let Ssp : Submodule ℂ E := Submodule.span ℂ (Set.range hbE)
    have : Module.Finite ℂ Ssp := Module.Finite.span_of_finite ℂ (Set.finite_range hbE)
    have hsp_closed : IsClosed (Ssp : Set E) := Ssp.closed_of_finiteDimensional
    have htop : Ssp = ⊤ := by
      rw [← hbE.dense_span]
      exact SetLike.coe_injective hsp_closed.closure_eq.symm
    exact Module.Finite.of_surjective
      (LinearEquiv.ofTop Ssp htop).toLinearMap (LinearEquiv.ofTop Ssp htop).surjective
  -- `T` commutes with all `L c` and `(L c).adjoint`
  have hT_L : ∀ c : R.Space, T.comp (L c) = (L c).comp T := fun c => by
    ext w
    simp only [T, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.comp_apply (L a), hL_mul a c, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply (L a).adjoint, hL_adj_comm a c,
      ContinuousLinearMap.comp_apply]
  have hT_Ladj : ∀ c : R.Space, T.comp (L c).adjoint = (L c).adjoint.comp T := fun c => by
    have := congrArg ContinuousLinearMap.adjoint (hT_L c)
    have hTadj : ContinuousLinearMap.adjoint T = T := by
      simp [T, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    simpa only [ContinuousLinearMap.adjoint_comp, hTadj] using this.symm
  -- Nonzero `*-invariant` submodules `W ≤ E`
  let IsInv (W : Submodule ℂ R.Space) : Prop :=
    W ≤ E ∧ W ≠ ⊥ ∧ (∀ c : R.Space, ∀ w ∈ W, L c w ∈ W) ∧
      (∀ c : R.Space, ∀ w ∈ W, (L c).adjoint w ∈ W)
  have hE_inv : IsInv E := by
    refine ⟨le_rfl, hE_ne, fun c w hw => ?_, fun c w hw => ?_⟩
    · rw [hE_mem] at hw ⊢
      rw [← ContinuousLinearMap.comp_apply, hT_L c, ContinuousLinearMap.comp_apply, hw, map_smul]
    · rw [hE_mem] at hw ⊢
      rw [← ContinuousLinearMap.comp_apply, hT_Ladj c, ContinuousLinearMap.comp_apply, hw, map_smul]
  have hex_dim : ∃ n : ℕ, ∃ W : Submodule ℂ R.Space, IsInv W ∧ Module.finrank ℂ W = n :=
    ⟨Module.finrank ℂ E, E, hE_inv, rfl⟩
  classical
  let n₀ : ℕ := Nat.find hex_dim
  obtain ⟨W, hW_inv, hW_dim⟩ := Nat.find_spec hex_dim
  have hW_min : ∀ W' : Submodule ℂ R.Space, IsInv W' → n₀ ≤ Module.finrank ℂ W' :=
    fun W' hW' => Nat.find_min' hex_dim ⟨W', hW', rfl⟩
  have hW_fd : FiniteDimensional ℂ W :=
    Module.Finite.of_injective (Submodule.inclusion hW_inv.1) (Submodule.inclusion_injective _)
  have hW_nontriv : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_inv.2.1
  -- Every `L c` acts as a scalar on `W`
  have hW_scalar : ∀ c : R.Space, ∃ z : ℂ, ∀ w ∈ W, L c w = z • w := fun c => by
    let fc : Module.End ℂ W :=
      { toFun := fun w => ⟨L c w.1, hW_inv.2.2.1 c w.1 w.2⟩
        map_add' := fun u v => Subtype.ext (map_add (L c) u.1 v.1)
        map_smul' := fun r u => Subtype.ext (map_smul (L c) r u.1) }
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue fc
    let K : Submodule ℂ R.Space :=
      { carrier := {w : R.Space | w ∈ W ∧ L c w = z • w}
        add_mem' := fun {u v} ⟨huW, hu⟩ ⟨hvW, hv⟩ =>
          ⟨W.add_mem huW hvW, by rw [map_add, hu, hv, smul_add]⟩
        zero_mem' := ⟨W.zero_mem, by simp⟩
        smul_mem' := fun r {u} ⟨huW, hu⟩ =>
          ⟨W.smul_mem r huW, by rw [map_smul, hu, smul_comm]⟩ }
    have hKW : K ≤ W := fun _ hw => hw.1
    have hK_ne : K ≠ ⊥ := by
      obtain ⟨⟨w, hwW⟩, hw_mem, hw_ne⟩ := (Submodule.ne_bot_iff _).mp hz
      refine (Submodule.ne_bot_iff _).mpr ⟨w, ⟨hwW, ?_⟩, fun h0 => hw_ne (Subtype.ext h0)⟩
      exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_mem)
    have hK_inv : IsInv K := by
      refine ⟨hKW.trans hW_inv.1, hK_ne, fun d w ⟨hwW, hwc⟩ => ?_, fun d w ⟨hwW, hwc⟩ => ?_⟩
      · refine ⟨hW_inv.2.2.1 d w hwW, ?_⟩
        rw [← ContinuousLinearMap.comp_apply, hL_mul c d, ContinuousLinearMap.comp_apply,
          hwc, map_smul]
      · refine ⟨hW_inv.2.2.2 d w hwW, ?_⟩
        rw [← ContinuousLinearMap.comp_apply, ← hL_adj_comm d c, ContinuousLinearMap.comp_apply,
          hwc, map_smul]
    have hK_eq : K = W := Submodule.eq_of_le_of_finrank_eq hKW
      (le_antisymm (Submodule.finrank_mono hKW) (hW_dim ▸ hW_min K hK_inv))
    exact ⟨z, fun w hw => (hK_eq.symm ▸ hw : w ∈ K).2⟩
  -- Pick a unit vector `v ∈ W`
  obtain ⟨v₀, hv₀W, hv₀_ne⟩ := (Submodule.ne_bot_iff _).mp hW_inv.2.1
  let v : R.Space := ((‖v₀‖ : ℂ)⁻¹) • v₀
  have hvW : v ∈ W := W.smul_mem _ hv₀W
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have hv_inner : ⟪v, v⟫ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
  let χ : R.Space →L[ℂ] ℂ :=
    (innerSL ℂ v).comp
      (m.hom.comp ((toComplCLM (R.Space ⊗[ℂ] R.Space)).comp ((tmulCLM R.Space R.Space).flip v)))
  have hLv : ∀ c : R.Space, L c v = χ c • v := fun c => by
    obtain ⟨z, hz⟩ := hW_scalar c
    have h1 : L c v = z • v := hz v hvW
    have h2 : χ c = z := by
      change ⟪v, L c v⟫ = z
      rw [h1, inner_smul_right, hv_inner, mul_one]
    rw [h2, h1]
  have hLadj_v : ∀ c : R.Space, (L c).adjoint v = star (χ c) • v := fun c => by
    let S : R.Space →L[ℂ] R.Space := L c - χ c • ContinuousLinearMap.id ℂ R.Space
    have hSadj : S.adjoint = (L c).adjoint - star (χ c) • ContinuousLinearMap.id ℂ R.Space := by
      ext u
      refine ext_inner_left ℂ fun w => ?_
      simp [S, ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
        inner_smul_left, inner_smul_right]
    have hScomm : S.adjoint.comp S = S.comp S.adjoint := by
      simp only [S, hSadj, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hL_adj_comm c c,
        smul_sub, smul_smul, mul_comm (χ c) (star (χ c))]
      abel
    have hSv : S v = 0 := by simp [S, hLv c]
    have h0 : ⟪S.adjoint v, S.adjoint v⟫ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
        ← hScomm, ContinuousLinearMap.comp_apply, hSv, map_zero, inner_zero_right]
    have hSadj_v : S.adjoint v = 0 := inner_self_eq_zero.mp h0
    rw [hSadj] at hSadj_v
    exact sub_eq_zero.mp (by simpa using hSadj_v)
  -- Riesz vector `e` for `χ`: `⟪e, c⟫ = χ c`
  let e : R.Space := (InnerProductSpace.toDual ℂ R.Space).symm χ
  have he_inner : ∀ c : R.Space, ⟪e, c⟫ = χ c := fun c =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := R.Space) (x := c) (y := χ)
  have hδv : δ.hom v = ctmul e v := by
    refine compl_tensor_eq_of_inner fun p q => ?_
    rw [← hL_adj_inner p v q, hLadj_v p, inner_smul_right, ctmul_inner,
      ← inner_conj_symm p e, he_inner p]
    rfl
  -- Cocommutativity implies `e = α • v` with `‖α‖ = 1`
  have hve : ctmul v e = ctmul e v := by
    have h0 : (β_ R R).hom.hom (δ.hom v) = δ.hom v :=
      congrArg (fun k : R ⟶ R ⊗ R => k.hom v) hcocm
    rwa [hδv, repBraiding_hom_ctmul] at h0
  let α : ℂ := ⟪v, e⟫
  have he_eq : e = α • v := by
    refine ext_inner_left ℂ fun y => ?_
    have h1 := congrArg (fun u => ⟪ctmul v y, u⟫) hve
    simp only [ctmul_inner, hv_inner, one_mul] at h1
    exact h1.trans (inner_smul_right y v α).symm
  have hα_norm : ‖α‖ = 1 := by
    have := congrArg norm hδv
    rw [hδ_iso, hv_norm, he_eq, ctmul_smul_left, norm_smul, ctmul_norm, hv_norm, mul_one,
      mul_one] at this
    exact this.symm
  have he_norm : ‖e‖ = 1 := by rw [he_eq, norm_smul, hα_norm, hv_norm, mul_one]
  have hδe : δ.hom e = ctmul e e :=
    calc δ.hom e = δ.hom (α • v) := congrArg δ.hom he_eq
      _ = α • δ.hom v := map_smul δ.hom α v
      _ = α • ctmul e v := congrArg (α • ·) hδv
      _ = ctmul e (α • v) := (ctmul_smul_right α e v).symm
      _ = ctmul e e := congrArg (ctmul e) he_eq.symm
  -- `e₀ = e = α • v` is group-like of norm 1
  refine ⟨e, he_norm, hδe, fun w => ?_⟩
  change L e w = ⟪e, w⟫ • e
  have hLee : L e e = e := by
    have h0 : m.hom (δ.hom e) = e := congrArg (fun k : R ⟶ R => k.hom e) hspec
    rwa [hδe] at h0
  have he_in : ⟪e, e⟫ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, he_norm]; norm_num
  let w' : R.Space := w - ⟪e, w⟫ • e
  have hw'_orth : ⟪e, w'⟫ = 0 := by rw [inner_sub_right, inner_smul_right, he_in, mul_one, sub_self]
  have hLw' : L e w' = 0 := by
    by_cases hw'0 : w' = 0
    · simp [hw'0]
    · let u : ULift.{u} (Fin 2) → R.Space := fun i =>
        if i.down = 0 then e else ((‖w'‖ : ℂ)⁻¹) • w'
      have hu : Orthonormal ℂ u := by
        rw [orthonormal_iff_ite]
        rintro ⟨i⟩ ⟨j⟩
        fin_cases i <;> fin_cases j
        · simp [u, inner_self_eq_norm_sq_to_K, he_norm]
        · simp [u, inner_smul_right, hw'_orth]
        · simp [u, inner_smul_left, ← inner_conj_symm w' e, hw'_orth]
        · have hn : ‖((‖w'‖ : ℂ)⁻¹) • w'‖ = 1 := by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw'0)]
          simp [u, inner_self_eq_norm_sq_to_K, hn]
      let s : Finset (ULift.{u} (Fin 2)) := {ULift.up 0, ULift.up 1}
      have hne01 : (ULift.up 0 : ULift.{u} (Fin 2)) ≠ ULift.up 1 :=
        fun h => Fin.zero_ne_one (ULift.up.inj h)
      have hbd := hHS_fin hu s e
      rw [Finset.sum_pair hne01] at hbd
      have hu0 : ‖L e (u (ULift.up 0))‖ ^ 2 = 1 := by simp [u, hLee, he_norm]
      have hu1 : u (ULift.up 1) = ((‖w'‖ : ℂ)⁻¹) • w' := rfl
      rw [hu0, hu1, he_norm, one_pow] at hbd
      have hsq : ‖L e (((‖w'‖ : ℂ)⁻¹) • w')‖ ^ 2 ≤ 0 := by linarith
      have h0 : L e (((‖w'‖ : ℂ)⁻¹) • w') = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
      rw [map_smul] at h0
      have hc : ((‖w'‖ : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw'0))
      exact (smul_eq_zero.mp h0).resolve_left hc
  have : L e w - ⟪e, w⟫ • e = 0 := by simpa [w', map_sub, map_smul, hLee] using hLw'
  exact sub_eq_zero.mp this

/-- The strongly continuous left regular representation `L²(G, μ)` of a locally compact Hausdorff
group `G` with respect to a left Haar measure `μ`. -/
noncomputable def haarRegRep (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] : UnitaryRep.{u} G :=
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar (G := G)
  have hmp : ∀ g : G, MeasurePreserving (fun x : G => g⁻¹ * x) μ μ :=
    fun g => measurePreserving_mul_left μ g⁻¹
  let act (g : G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearEquiv :=
        { toLinearMap := (Lp.compMeasurePreservingₗᵢ ℂ (fun x : G => g⁻¹ * x) (hmp g)).toLinearMap
          invFun := Lp.compMeasurePreserving (fun x : G => g⁻¹⁻¹ * x) (hmp g⁻¹)
          left_inv := fun f => by
            change Lp.compMeasurePreserving (fun x : G => g⁻¹⁻¹ * x) (hmp g⁻¹)
              (Lp.compMeasurePreserving (fun x : G => g⁻¹ * x) (hmp g) f) = f
            have hc := (Lp.compMeasurePreserving_comp_apply f (hmp g) (hmp g⁻¹)).symm
            have hid : ((fun x : G => g⁻¹ * x) ∘ (fun x : G => g⁻¹⁻¹ * x)) = id := by
              funext x; simp
            simpa only [hid, Lp.compMeasurePreserving_id_apply] using hc
          right_inv := fun f => by
            change Lp.compMeasurePreserving (fun x : G => g⁻¹ * x) (hmp g)
              (Lp.compMeasurePreserving (fun x : G => g⁻¹⁻¹ * x) (hmp g⁻¹) f) = f
            have hc := (Lp.compMeasurePreserving_comp_apply f (hmp g⁻¹) (hmp g)).symm
            have hid : ((fun x : G => g⁻¹⁻¹ * x) ∘ (fun x : G => g⁻¹ * x)) = id := by
              funext x; simp
            simpa only [hid, Lp.compMeasurePreserving_id_apply] using hc }
      norm_map' := fun f => Lp.norm_compMeasurePreserving f (hmp g) }
  { Space := Lp ℂ 2 μ
    ρ :=
      { toFun := act
        map_one' := LinearIsometryEquiv.ext fun f => by
          change Lp.compMeasurePreserving (fun x : G => (1 : G)⁻¹ * x) (hmp 1) f = f
          have hid : (fun x : G => (1 : G)⁻¹ * x) = id := by funext x; simp
          simp only [hid, Lp.compMeasurePreserving_id_apply]
        map_mul' := fun g h => LinearIsometryEquiv.ext fun f => by
          change Lp.compMeasurePreserving (fun x : G => (g * h)⁻¹ * x) (hmp (g * h)) f =
            Lp.compMeasurePreserving (fun x : G => g⁻¹ * x) (hmp g)
              (Lp.compMeasurePreserving (fun x : G => h⁻¹ * x) (hmp h) f)
          have hc := Lp.compMeasurePreserving_comp_apply f (hmp h) (hmp g)
          have hfn : ((fun x : G => h⁻¹ * x) ∘ (fun x : G => g⁻¹ * x)) =
              (fun x : G => (g * h)⁻¹ * x) := by funext x; simp [mul_assoc]
          simpa only [hfn] using hc }
    continuous_act := fun f => by
      let sh : C(G × G, G) := ⟨fun p => p.1⁻¹ * p.2, continuous_fst.inv.mul continuous_snd⟩
      exact continuous_const.compMeasurePreservingLp sh.curry.continuous (fun g => hmp g)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) }

lemma haarRegRep_ne_self_of_ne_one {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    {h₀ : G} (hh₀ : h₀ ≠ 1) :
    ∃ f : (haarRegRep G).Space, (haarRegRep G).ρ h₀ f ≠ f := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar (G := G)
  have h1_ne : (1 : G) ≠ h₀ := hh₀.symm
  obtain ⟨U₁, U₂, hU₁, hU₂, h1U₁, hhU₂, hdisj⟩ := t2_separation h1_ne
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hV_nhds : U₁ ∩ ((fun x : G => h₀ * x) ⁻¹' U₂) ∩ K ∈ nhds (1 : G) :=
    Filter.inter_mem
      (Filter.inter_mem (hU₁.mem_nhds h1U₁)
        ((hU₂.preimage (continuous_const_mul h₀)).mem_nhds (by simpa using hhU₂)))
      hK_nhds
  obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp hV_nhds
  have hU_disj : Disjoint ((fun x : G => h₀⁻¹ * x) ⁻¹' U) U := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hxU₂ : x ∈ U₂ := by
      have hmem := (hU_sub hx₁).1.2
      simpa [mul_inv_cancel_left] using hmem
    have hxU₁ : x ∈ U₁ := (hU_sub hx₂).1.1
    exact Set.disjoint_left.mp hdisj hxU₁ hxU₂
  have hU_fin : μ U ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (measure_mono fun x hx => (hU_sub hx).2) hK_comp.measure_lt_top)
  have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨1, h1U⟩
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  let f : Lp ℂ 2 μ := indicatorConstLp 2 hU_meas hU_fin (1 : ℂ)
  refine ⟨f, fun heq => ?_⟩
  have hmp : MeasurePreserving (fun x : G => h₀⁻¹ * x) μ μ := measurePreserving_mul_left μ h₀⁻¹
  have hW_meas : MeasurableSet ((fun x : G => h₀⁻¹ * x) ⁻¹' U) :=
    hU_meas.preimage (continuous_const_mul h₀⁻¹).measurable
  have hW_fin : μ ((fun x : G => h₀⁻¹ * x) ⁻¹' U) ≠ ⊤ := by
    rwa [hmp.measure_preimage hU_meas.nullMeasurableSet]
  let f' : Lp ℂ 2 μ := indicatorConstLp 2 hW_meas hW_fin (1 : ℂ)
  have hff' : f' = f :=
    (Lp.indicatorConstLp_compMeasurePreserving hU_meas hU_fin (1 : ℂ) hmp).trans heq
  have hin₁ : ⟪f', f⟫ = (0 : ℂ) := by
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one hW_meas hU_meas hW_fin hU_fin,
      hU_disj.inter_eq]
    simp [Measure.real]
  have hin₂ : ⟪f', f⟫ = (μ.real U : ℂ) := by
    rw [hff', L2.inner_indicatorConstLp_one_indicatorConstLp_one hU_meas hU_meas hU_fin hU_fin,
      Set.inter_self]
    rfl
  have hreal0 : μ.real U = 0 := Complex.ofReal_eq_zero.mp (hin₂.symm.trans hin₁)
  exact (ENNReal.toReal_pos hU_pos.ne' hU_fin).ne' hreal0

lemma discrete_of_hasDiscreteRegularObject (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (h : HasDiscreteRegularObject (repCat G)) : DiscreteTopology G := by
  rcases h with ⟨(R : UnitaryRep.{u} G), (δ : R ⟶ R ⊗ R), hdata⟩
  obtain ⟨e₀, he₀_norm, he₀_δ, he₀_mul⟩ := exists_grouplike_unit R δ hdata
  let m : R ⊗ R ⟶ R := repDagger δ
  -- Distinct group-like unit vectors are orthogonal, hence at distance `√2 > 1`
  have hgl_sep : ∀ g : G, ‖R.ρ g e₀ - e₀‖ < 1 → R.ρ g e₀ = e₀ := fun g hlt => by
    let e₁ : R.Space := R.ρ g e₀
    have he₁_norm : ‖e₁‖ = 1 := (R.ρ g).norm_map e₀ |>.trans he₀_norm
    have he₁_δ : δ.hom e₁ = ctmul e₁ e₁ := by
      change δ.hom (R.ρ g e₀) = ctmul (R.ρ g e₀) (R.ρ g e₀)
      rw [δ.equivariant g e₀, he₀_δ, repTensor_ρ_ctmul]
    have hidem : ⟪e₁, e₀⟫ = ⟪e₁, e₀⟫ * ⟪e₁, e₀⟫ := by
      have hspec : m.hom (δ.hom e₁) = e₁ := congrArg (fun k : R ⟶ R => k.hom e₁) hdata.2.1
      calc ⟪e₁, e₀⟫ = ⟪m.hom (δ.hom e₁), e₀⟫ := by rw [hspec]
        _ = ⟪δ.hom e₁, δ.hom e₀⟫ := ContinuousLinearMap.adjoint_inner_left δ.hom _ _
        _ = ⟪e₁, e₀⟫ * ⟪e₁, e₀⟫ := by rw [he₁_δ, he₀_δ, ctmul_inner]
    have h01 : ⟪e₁, e₀⟫ = 0 ∨ ⟪e₁, e₀⟫ = 1 := by
      have : ⟪e₁, e₀⟫ * (⟪e₁, e₀⟫ - 1) = 0 := by linear_combination -hidem
      exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp
    rcases h01 with h0 | h1
    · exfalso
      have h0' : ⟪e₀, e₁⟫ = 0 := by rw [← inner_conj_symm e₀ e₁, h0, map_zero]
      have hsq : ‖e₁ - e₀‖ ^ 2 = 2 := by
        have hc : ((‖e₁ - e₀‖ ^ 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
          calc ((‖e₁ - e₀‖ ^ 2 : ℝ) : ℂ) = ⟪e₁ - e₀, e₁ - e₀⟫ := by
                simp [inner_self_eq_norm_sq_to_K]
            _ = (2 : ℂ) := by
                rw [inner_sub_left, inner_sub_right, inner_sub_right, h0, h0']
                simp [inner_self_eq_norm_sq_to_K, he₁_norm, he₀_norm]
                norm_num
            _ = ((2 : ℝ) : ℂ) := by norm_num
        exact Complex.ofReal_injective hc
      have hlt2 : ‖e₁ - e₀‖ ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
      linarith
    · have h1' : ⟪e₀, e₁⟫ = 1 := by rw [← inner_conj_symm e₀ e₁, h1, map_one]
      have hsq : ‖e₁ - e₀‖ ^ 2 = 0 := by
        have hc : ((‖e₁ - e₀‖ ^ 2 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by
          calc ((‖e₁ - e₀‖ ^ 2 : ℝ) : ℂ) = ⟪e₁ - e₀, e₁ - e₀⟫ := by
                simp [inner_self_eq_norm_sq_to_K]
            _ = 0 := by
                rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h1']
                simp [inner_self_eq_norm_sq_to_K, he₁_norm, he₀_norm]
            _ = ((0 : ℝ) : ℂ) := by norm_num
        exact Complex.ofReal_injective hc
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  -- The stabilizer `H = {g | R.ρ g e₀ = e₀}` is open
  let H : Set G := {g : G | R.ρ g e₀ = e₀}
  have hH_eq : H = (fun g : G => R.ρ g e₀) ⁻¹' Metric.ball e₀ 1 := by
    ext g
    change R.ρ g e₀ = e₀ ↔ dist (R.ρ g e₀) e₀ < 1
    rw [dist_eq_norm]
    exact ⟨fun hg => by simp [hg], hgl_sep g⟩
  have hH_open : IsOpen H := by
    rw [hH_eq]
    exact Metric.isOpen_ball.preimage (R.continuous_act e₀)
  -- Right-module separation against `V = L²(G)` forces `H = {1}`
  have hH_triv : H = {1} := by
    ext h₀
    change R.ρ h₀ e₀ = e₀ ↔ h₀ = 1
    refine ⟨fun hh₀ => ?_, fun hh₀ => by subst hh₀; simp⟩
    by_contra hne
    let V : UnitaryRep.{u} G := haarRegRep G
    obtain ⟨f, hf⟩ := haarRegRep_ne_self_of_ne_one hne
    let z₀ : (V ⊗ R).Space := ctmul (V.ρ h₀ f - f) e₀
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [ctmul_norm, he₀_norm, mul_one, norm_zero, norm_eq_zero, sub_eq_zero] at this
      exact hf this
    -- Closed `G`-invariant subspace `S` generated by the orbit of `z₀`
    let S₀ : Submodule ℂ (V ⊗ R).Space :=
      Submodule.span ℂ (Set.range fun g : G => (V ⊗ R).ρ g z₀)
    let S : Submodule ℂ (V ⊗ R).Space := S₀.topologicalClosure
    have : S.HasOrthogonalProjection := inferInstance
    have hS_inv : ∀ g : G, ∀ u ∈ S, (V ⊗ R).ρ g u ∈ S := fun g u hu => by
      have hmap : ∀ w ∈ S₀, (V ⊗ R).ρ g w ∈ S := fun w hw => by
        refine Submodule.span_induction ?_ (by simp)
          (fun p q _ _ hp hq => by rw [map_add]; exact S.add_mem hp hq)
          (fun c p _ hp => by rw [map_smul]; exact S.smul_mem c hp) hw
        rintro _ ⟨k, rfl⟩
        have hmul : (V ⊗ R).ρ g ((V ⊗ R).ρ k z₀) = (V ⊗ R).ρ (g * k) z₀ := by
          rw [map_mul]; rfl
        rw [hmul]
        exact S₀.le_topologicalClosure (Submodule.subset_span ⟨g * k, rfl⟩)
      exact closure_minimal hmap
        (S₀.isClosed_topologicalClosure.preimage ((V ⊗ R).ρ g).continuous) hu
    let P : (V ⊗ R).Space →L[ℂ] (V ⊗ R).Space := S.starProjection
    have hP_eq : ∀ (g : G) (u : (V ⊗ R).Space), P ((V ⊗ R).ρ g u) = (V ⊗ R).ρ g (P u) :=
      fun g u => by
        have h1 : P u ∈ S := S.starProjection_apply_mem u
        have h2 : u - P u ∈ Sᗮ := S.sub_starProjection_mem_orthogonal u
        have h3 : (V ⊗ R).ρ g (P u) ∈ S := hS_inv g (P u) h1
        have h4 : (V ⊗ R).ρ g u - (V ⊗ R).ρ g (P u) ∈ Sᗮ := by
          rw [← map_sub, Submodule.mem_orthogonal]
          intro s hs
          have hs' : (V ⊗ R).ρ g⁻¹ s ∈ S := hS_inv g⁻¹ s hs
          have hgs : (V ⊗ R).ρ g ((V ⊗ R).ρ g⁻¹ s) = s := by
            have hm := (V ⊗ R).ρ.map_mul g g⁻¹
            rw [mul_inv_cancel, map_one] at hm
            exact (LinearIsometryEquiv.congr_fun hm s).symm
          rw [← hgs, LinearIsometryEquiv.inner_map_map]
          exact (Submodule.mem_orthogonal S _).mp h2 _ hs'
        exact S.eq_starProjection_of_mem_orthogonal h3 h4
    let a : V ⊗ R ⟶ V ⊗ R := ⟨P, hP_eq⟩
    let b : V ⊗ R ⟶ V ⊗ R := ⟨0, fun _ _ => by simp⟩
    have hz₀_S : z₀ ∈ S := S₀.le_topologicalClosure
      (Submodule.subset_span ⟨(1 : G), by simp⟩)
    have hab : a ≠ b := fun heq => hz₀_ne <| by
      have h0 : P z₀ = 0 := congrArg (fun k : V ⊗ R ⟶ V ⊗ R => k.hom z₀) heq
      have hself : P z₀ = z₀ :=
        S.eq_starProjection_of_mem_orthogonal hz₀_S (by rw [sub_self]; exact Sᗮ.zero_mem)
      exact hself.symm.trans h0
    obtain ⟨(π : V ⊗ R ⟶ R), hπ_mod, hπ_ne⟩ := hdata.2.2.2.2.2 V (V ⊗ R) a b hab
    -- Yet `π.hom (ctmul f e₀) ∈ ℂ • e₀` is fixed by `R.ρ h₀`, so `π.hom z₀ = 0`
    have hπ_line : π.hom (ctmul f e₀) = ⟪e₀, π.hom (ctmul f e₀)⟫ • e₀ := by
      have he₀_mul' : ∀ w : R.Space, m.hom (ctmul e₀ w) = ⟪e₀, w⟫ • e₀ := he₀_mul
      have he₀_m : m.hom (ctmul e₀ e₀) = e₀ := by
        have h0 := he₀_mul' e₀
        rw [inner_self_eq_norm_sq_to_K, he₀_norm] at h0
        simpa using h0
      have hmod : π.hom ((𝟙 V ⊗ₘ m).hom ((α_ V R R).hom.hom (ctmul (ctmul f e₀) e₀))) =
          m.hom ((π ⊗ₘ 𝟙 R).hom (ctmul (ctmul f e₀) e₀)) :=
        congrArg (fun k : (V ⊗ R) ⊗ R ⟶ R => k.hom (ctmul (ctmul f e₀) e₀)) hπ_mod
      rw [repAssociator_hom_ctmul, repTensorHom_ctmul, repTensorHom_ctmul] at hmod
      change π.hom (ctmul f (m.hom (ctmul e₀ e₀))) =
        m.hom (ctmul (π.hom (ctmul f e₀)) e₀) at hmod
      rw [he₀_m] at hmod
      have hm_swap : m.hom (ctmul (π.hom (ctmul f e₀)) e₀) =
          m.hom (ctmul e₀ (π.hom (ctmul f e₀))) := by
        have hm_c : (β_ R R).hom ≫ m = m := hdata.mul_comm
        have h2 : m.hom ((β_ R R).hom.hom (ctmul (π.hom (ctmul f e₀)) e₀)) =
            m.hom (ctmul (π.hom (ctmul f e₀)) e₀) :=
          congrArg (fun k : R ⊗ R ⟶ R => k.hom (ctmul (π.hom (ctmul f e₀)) e₀)) hm_c
        rw [repBraiding_hom_ctmul] at h2
        exact h2.symm
      exact (hmod.trans hm_swap).trans (he₀_mul' (π.hom (ctmul f e₀)))
    have hπ_z₀ : π.hom z₀ = 0 := by
      simp only [z₀, ctmul_sub_left, map_sub]
      have hfix : π.hom (ctmul (V.ρ h₀ f) e₀) = π.hom (ctmul f e₀) := by
        conv_lhs => rw [← hh₀]
        rw [← repTensor_ρ_ctmul, π.equivariant, hπ_line, map_smul, hh₀, ← hπ_line]
      exact sub_eq_zero.mpr hfix
    have hπ_S : ∀ u ∈ S, π.hom u = 0 := fun u hu => by
      have hS₀ : ∀ w ∈ S₀, π.hom w = 0 := fun w hw => by
        refine Submodule.span_induction ?_ (map_zero _)
          (fun p q _ _ hp hq => by rw [map_add, hp, hq, add_zero])
          (fun c p _ hp => by rw [map_smul, hp, smul_zero]) hw
        rintro _ ⟨g, rfl⟩
        rw [π.equivariant, hπ_z₀, map_zero]
      exact closure_minimal hS₀ (isClosed_eq π.hom.continuous continuous_const) hu
    apply hπ_ne
    refine intertwiner_ext fun u => ?_
    change π.hom (P u) = π.hom 0
    rw [map_zero]
    exact hπ_S (P u) (S.starProjection_apply_mem u)
  exact discreteTopology_iff_isOpen_singleton_one.mpr (hH_triv ▸ hH_open)

end PropertyToDiscrete

end Mo457815Proof

theorem OMA.solution : type_of% @OMA.S_mo_457815.main :=
  ⟨Mo457815Proof.HasDiscreteRegularObject,
    Mo457815Proof.hasDiscreteRegularObject_iff_of_equiv,
    fun G _ _ _ _ _ =>
      ⟨Mo457815Proof.discrete_of_hasDiscreteRegularObject G,
        fun _ => Mo457815Proof.hasDiscreteRegularObject_of_discrete G⟩⟩
