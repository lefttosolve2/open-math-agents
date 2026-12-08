import OMAStatements.S_mo_275512
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases

/-!
# Disproof of MathOverflow 275512: Euler form and tilting modules

We construct two finite-dimensional hereditary representation-finite `ℂ`-algebras with the same
underlying unoriented Gabriel quiver `0 — 1 — 2` (Dynkin type `A₃`):
* `A₁ = ℂ(2 → 1 → 0)`, the `6`-dimensional upper-triangular path algebra of the linearly oriented
  `A₃` quiver, realized as a subalgebra of `M₃(ℂ)`;
* `A₂ = ℂ(0 → 1 ← 2)`, the `5`-dimensional path algebra of the sink-oriented `A₃` quiver,
  realized as a subalgebra of `M₃(ℂ)`.

Classifying all finitely generated indecomposable left modules over `A₁` and `A₂` (six isomorphism
classes each) and computing `f(M, N) = dim_ℂ Ext¹(M, N) - dim_ℂ Hom(M, N)` via explicit projective
resolutions, we show that `f_{A₁}(M, N) ≤ 4` for every pair of basic left `A₁`-modules `M, N`,
whereas the basic tilting left `A₂`-modules `T_slice = S₀ ⊕ S₂ ⊕ I₁` and `T_reg = P₀ ⊕ P₁ ⊕ P₂`
satisfy `f_{A₂}(T_slice, T_reg) = 5`. Consequently, no bijection between the isomorphism classes of
basic tilting modules of `A₁` and `A₂` preserves the Euler form.
-/

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_275512
open scoped BigOperators

namespace MO275512

/-! ### Part 1: General `Ext¹`, Euler form, projective dimension, and direct-sum lemmas -/

section Homological

variable {A : Type} [Ring A] [Algebra ℂ A]

noncomputable def precompHom {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (N : ModuleCat.{0} A) :
    (Y ⟶ N) →ₗ[ℂ] (X ⟶ N) where
  toFun u := f ≫ u
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := by simp

noncomputable def ext1Delta {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    (N : ModuleCat.{0} A) : (S.X₁ ⟶ N) →ₗ[ℂ] Ext S.X₃ N 1 where
  toFun u := hS.extClass.comp (Ext.mk₀ u) (add_zero 1)
  map_add' u v := by rw [Ext.mk₀_add, Ext.comp_add]
  map_smul' c u := by rw [Ext.mk₀_smul, Ext.comp_smul]; rfl

lemma ext1Delta_surj {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{0} A) :
    Function.Surjective (ext1Delta hS N) := by
  intro y
  have hy : (Ext.mk₀ S.g).comp y (zero_add 1) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS (Y := N) y hy (add_zero 1)
  refine ⟨Ext.homEquiv₀ x₁, ?_⟩
  change hS.extClass.comp (Ext.mk₀ (Ext.homEquiv₀ x₁)) (add_zero 1) = y
  rwa [Ext.mk₀_homEquiv₀_apply]

lemma ext1Delta_ker {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    (N : ModuleCat.{0} A) :
    LinearMap.ker (ext1Delta hS N) = LinearMap.range (precompHom S.f N) := by
  ext u
  constructor
  · intro hu
    have hu' : hS.extClass.comp (Ext.mk₀ u) (add_zero 1) = 0 := hu
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS (Y := N) (Ext.mk₀ u) (add_zero 1) hu'
    refine ⟨Ext.homEquiv₀ x₂, ?_⟩
    apply (Ext.mk₀_bijective _ _).1
    change Ext.mk₀ (S.f ≫ Ext.homEquiv₀ x₂) = Ext.mk₀ u
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
    exact hx₂
  · rintro ⟨v, rfl⟩
    change hS.extClass.comp (Ext.mk₀ (S.f ≫ v)) (add_zero 1) = 0
    rw [← Ext.mk₀_comp_mk₀, hS.extClass_comp_assoc]

noncomputable def ext1QuotEquiv {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{0} A) :
    ((S.X₁ ⟶ N) ⧸ LinearMap.range (precompHom S.f N)) ≃ₗ[ℂ] Ext S.X₃ N 1 :=
  (Submodule.quotEquivOfEq _ _ (ext1Delta_ker hS N).symm).trans
    ((ext1Delta hS N).quotKerEquivOfSurjective (ext1Delta_surj hS N))

noncomputable def homKerEquiv {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    (N : ModuleCat.{0} A) :
    (S.X₃ ⟶ N) ≃ₗ[ℂ] LinearMap.ker (precompHom S.f N) := by
  let ψ : (S.X₃ ⟶ N) →ₗ[ℂ] (S.X₂ ⟶ N) := precompHom S.g N
  have hinj : Function.Injective ψ := fun u v huv => by
    apply ModuleCat.hom_ext; ext x
    obtain ⟨y, rfl⟩ := hS.moduleCat_surjective_g x
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp huv) y
  have hrange : LinearMap.range ψ = LinearMap.ker (precompHom S.f N) := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      change S.f ≫ S.g ≫ u = 0
      rw [← Category.assoc, S.zero, Limits.zero_comp]
    · intro hw
      have hfw : S.f ≫ w = 0 := hw
      have hsurj := hS.moduleCat_surjective_g
      have hker : ∀ y : S.X₂, S.g y = 0 → w y = 0 := fun y hy => by
        obtain ⟨x, rfl⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact y).mp hy
        exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hfw) x
      refine ⟨ModuleCat.ofHom
        { toFun := fun z => w (hsurj z).choose
          map_add' := fun z₁ z₂ => by
            have := hker ((hsurj (z₁ + z₂)).choose - ((hsurj z₁).choose + (hsurj z₂).choose))
              (by simp [map_sub, map_add, (hsurj _).choose_spec])
            rwa [map_sub, map_add, sub_eq_zero] at this
          map_smul' := fun a z => by
            have := hker ((hsurj (a • z)).choose - a • (hsurj z).choose)
              (by simp [map_sub, map_smul, (hsurj _).choose_spec])
            rw [map_sub, map_smul, sub_eq_zero] at this; exact this }, ?_⟩
      apply ModuleCat.hom_ext; ext y
      have := hker ((hsurj (S.g y)).choose - y) (by simp [map_sub, (hsurj _).choose_spec])
      exact sub_eq_zero.mp (by rwa [map_sub] at this)
  exact (LinearEquiv.ofInjective ψ hinj).trans (LinearEquiv.ofEq _ _ hrange)

lemma eulerForm_of_proj_res {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{0} A)
    [FiniteDimensional ℂ (S.X₁ ⟶ N)] [FiniteDimensional ℂ (S.X₂ ⟶ N)] :
    eulerForm ℂ S.X₃ N =
      (Module.finrank ℂ (S.X₁ ⟶ N) : ℤ) - (Module.finrank ℂ (S.X₂ ⟶ N) : ℤ) := by
  let φ := precompHom S.f N
  have hext : Module.finrank ℂ (Ext S.X₃ N 1) =
      Module.finrank ℂ ((S.X₁ ⟶ N) ⧸ LinearMap.range φ) :=
    (ext1QuotEquiv hS N).symm.finrank_eq
  have hhom : Module.finrank ℂ (S.X₃ ⟶ N) = Module.finrank ℂ (LinearMap.ker φ) :=
    (homKerEquiv hS N).finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  simp only [eulerForm, hext, hhom]
  omega

lemma ext1_subsingleton_of_surj {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{0} A)
    (hsurj : Function.Surjective (precompHom S.f N)) :
    Subsingleton (Ext S.X₃ N 1) := by
  have htop : LinearMap.range (precompHom S.f N) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have : Subsingleton ((S.X₁ ⟶ N) ⧸ LinearMap.range (precompHom S.f N)) := by
    rw [htop]; infer_instance
  exact (ext1QuotEquiv hS N).symm.toEquiv.subsingleton

omit [Algebra ℂ A] in
lemma hasProjDimLE1_of_proj_res {S : ShortComplex (ModuleCat.{0} A)} (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] :
    HasProjectiveDimensionLE S.X₃ 1 := by
  refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
  obtain ⟨k, rfl⟩ : ∃ k, i = 1 + (k + 1) := ⟨i - 2, by omega⟩
  have hg : (Ext.mk₀ S.g).comp e (zero_add _) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS (Y := Y) e hg rfl
  have hx₁ : x₁ = 0 := Ext.eq_zero_of_projective _
  rw [hx₁, Ext.comp_zero]

lemma eulerForm_congr {M₁ M₂ N₁ N₂ : ModuleCat.{0} A} (eM : M₁ ≅ M₂) (eN : N₁ ≅ N₂) :
    eulerForm ℂ M₁ N₁ = eulerForm ℂ M₂ N₂ := by
  let e1 : Ext M₁ N₁ 1 ≃ₗ[ℂ] Ext M₂ N₁ 1 :=
    { (Ext.mk₀ eM.inv).precompOfLinear ℂ N₁ (zero_add 1) with
      invFun := (Ext.mk₀ eM.hom).precompOfLinear ℂ N₁ (zero_add 1)
      left_inv := fun x => by
        change (Ext.mk₀ eM.hom).comp ((Ext.mk₀ eM.inv).comp x (zero_add 1)) (zero_add 1) = x
        rw [Ext.mk₀_comp_mk₀_assoc, eM.hom_inv_id, Ext.mk₀_id_comp]
      right_inv := fun x => by
        change (Ext.mk₀ eM.inv).comp ((Ext.mk₀ eM.hom).comp x (zero_add 1)) (zero_add 1) = x
        rw [Ext.mk₀_comp_mk₀_assoc, eM.inv_hom_id, Ext.mk₀_id_comp] }
  let e2 : Ext M₂ N₁ 1 ≃ₗ[ℂ] Ext M₂ N₂ 1 :=
    { (Ext.mk₀ eN.hom).postcompOfLinear ℂ M₂ (add_zero 1) with
      invFun := (Ext.mk₀ eN.inv).postcompOfLinear ℂ M₂ (add_zero 1)
      left_inv := fun x => by
        change (x.comp (Ext.mk₀ eN.hom) (add_zero 1)).comp (Ext.mk₀ eN.inv) (add_zero 1) = x
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, eN.hom_inv_id, Ext.comp_mk₀_id]
      right_inv := fun x => by
        change (x.comp (Ext.mk₀ eN.inv) (add_zero 1)).comp (Ext.mk₀ eN.hom) (add_zero 1) = x
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, eN.inv_hom_id, Ext.comp_mk₀_id] }
  let eh : (M₁ ⟶ N₁) ≃ₗ[ℂ] (M₂ ⟶ N₂) :=
    { toFun := fun u => eM.inv ≫ u ≫ eN.hom
      invFun := fun v => eM.hom ≫ v ≫ eN.inv
      left_inv := fun u => by simp
      right_inv := fun v => by simp
      map_add' := fun u v => by simp [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c u => by simp [Linear.smul_comp, Linear.comp_smul] }
  simp only [eulerForm, (e1.trans e2).finrank_eq, eh.finrank_eq]

omit [Algebra ℂ A] in
lemma proj_fin_pi {s : ℕ} (X : Fin s → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module A (X i)]
    (hX : ∀ i, Module.Projective A (X i)) : Module.Projective A (∀ i : Fin s, X i) := by
  refine Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hf => ?_
  have hl : ∀ i : Fin s, ∃ li : X i →ₗ[A] E, f.comp li = g.comp (LinearMap.single A X i) :=
    fun i => by have := hX i; exact Module.projective_lifting_property f (g.comp (LinearMap.single A X i)) hf
  choose l hl using hl
  refine ⟨{ toFun := fun x => ∑ i : Fin s, l i (x i)
            map_add' := fun x y => by simp [Finset.sum_add_distrib]
            map_smul' := fun a x => by simp [Finset.smul_sum] }, ?_⟩
  apply LinearMap.ext; intro (x : ∀ i : Fin s, X i)
  have hsum : ∑ i : Fin s, f (l i (x i)) = ∑ i : Fin s, g (Pi.single i (x i)) :=
    Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hl i) (x i)
  have hx : (∑ i : Fin s, (Pi.single i (x i) : ∀ j, X j)) = x := by
    funext j; simp [Finset.sum_apply]
  change f (∑ i : Fin s, l i (x i)) = g x
  rw [map_sum, hsum, ← map_sum, hx]

/-- A bundled 2-term projective resolution `0 → X₁ → X₂ → M → 0`. -/
structure ProjRes (A : Type) [Ring A] (M : ModuleCat.{0} A) where
  X₁ : ModuleCat.{0} A
  X₂ : ModuleCat.{0} A
  proj₁ : Module.Projective A X₁
  proj₂ : Module.Projective A X₂
  f : X₁ ⟶ X₂
  g : X₂ ⟶ M
  inj : Function.Injective f
  surj : Function.Surjective g
  exact : Function.Exact f g

def ProjRes.toShort {M : ModuleCat.{0} A} (R : ProjRes A M) : ShortComplex (ModuleCat.{0} A) :=
  ShortComplex.mk R.f R.g (by apply ModuleCat.hom_ext; ext x; exact R.exact.apply_apply_eq_zero x)

omit [Algebra ℂ A] in
lemma ProjRes.shortExact {M : ModuleCat.{0} A} (R : ProjRes A M) : R.toShort.ShortExact :=
  ModuleCat.shortComplex_shortExact R.toShort R.exact R.inj R.surj

def ProjRes.ofProjective (P : ModuleCat.{0} A) (hP : Module.Projective A P) : ProjRes A P where
  X₁ := ModuleCat.of A PUnit
  X₂ := P
  proj₁ := Module.Projective.of_equiv
    ({
       toFun := fun _ => PUnit.unit, invFun := fun _ => 0,
       left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => rfl,
       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : (Fin 0 → A) ≃ₗ[A] PUnit)
  proj₂ := hP
  f := ModuleCat.ofHom 0
  g := 𝟙 P
  inj := fun _ _ _ => Subsingleton.elim _ _
  surj := Function.surjective_id
  exact := fun _ => ⟨fun hx => ⟨PUnit.unit, hx.symm⟩, fun ⟨_, h⟩ => h.symm⟩

def ProjRes.pi {s : ℕ} {U : Fin s → ModuleCat.{0} A} (R : ∀ i, ProjRes A (U i)) :
    ProjRes A (ModuleCat.of A (∀ i : Fin s, U i)) where
  X₁ := ModuleCat.of A (∀ i : Fin s, (R i).X₁)
  X₂ := ModuleCat.of A (∀ i : Fin s, (R i).X₂)
  proj₁ := proj_fin_pi (fun i => (R i).X₁) (fun i => (R i).proj₁)
  proj₂ := proj_fin_pi (fun i => (R i).X₂) (fun i => (R i).proj₂)
  f := ModuleCat.ofHom (LinearMap.pi fun i => ((R i).f.hom).comp (LinearMap.proj i))
  g := ModuleCat.ofHom (LinearMap.pi fun i => ((R i).g.hom).comp (LinearMap.proj i))
  inj := fun _ _ h => funext fun i => (R i).inj (congrFun h i)
  surj := fun z => ⟨fun i => ((R i).surj (z i)).choose,
    funext fun i => ((R i).surj (z i)).choose_spec⟩
  exact := fun y =>
    ⟨fun hy => ⟨fun i => (((R i).exact (y i)).mp (congrFun hy i)).choose,
      funext fun i => (((R i).exact (y i)).mp (congrFun hy i)).choose_spec⟩,
     fun ⟨x, hx⟩ => hx ▸ funext fun i => ((R i).exact _).mpr ⟨x i, rfl⟩⟩

noncomputable def piHomEquiv {s : ℕ} (X : Fin s → ModuleCat.{0} A) (N : ModuleCat.{0} A) :
    (ModuleCat.of A (∀ i : Fin s, X i) ⟶ N) ≃ₗ[ℂ] (∀ i : Fin s, (X i ⟶ N)) where
  toFun u i := ModuleCat.ofHom (LinearMap.single A (fun j => (X j : Type)) i) ≫ u
  invFun v := ModuleCat.ofHom
    { toFun := fun x => ∑ i : Fin s, (v i).hom (x i)
      map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum] }
  left_inv u := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (x : ∀ i : Fin s, X i)
    have hx : (∑ i : Fin s, (Pi.single i (x i) : ∀ j : Fin s, X j)) = x := by
      funext j; simp [Finset.sum_apply]
    change ∑ i : Fin s, u.hom (Pi.single i (x i)) = u.hom x
    rw [← map_sum, hx]
  right_inv v := by
    funext i; apply ModuleCat.hom_ext; apply LinearMap.ext; intro (x : X i)
    let sx : ∀ j : Fin s, X j := Pi.single i x
    change ∑ j : Fin s, (v j).hom (sx j) = (v i).hom x
    rw [Finset.sum_eq_single i]
    · simp [sx]
    · intro j _ hji; simp [sx, Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  map_add' _ _ := by funext i; apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
  map_smul' _ _ := by funext i; apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl

noncomputable def homPiEquiv (M : ModuleCat.{0} A) {s : ℕ} (Y : Fin s → ModuleCat.{0} A) :
    (M ⟶ ModuleCat.of A (∀ j : Fin s, Y j)) ≃ₗ[ℂ] (∀ j : Fin s, (M ⟶ Y j)) where
  toFun u j := u ≫ ModuleCat.ofHom (LinearMap.proj j)
  invFun v := ModuleCat.ofHom (LinearMap.pi fun j => (v j).hom)
  left_inv _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; funext _; rfl
  right_inv _ := by funext _; apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ProjRes.eulerForm_eq {M : ModuleCat.{0} A} (R : ProjRes A M) (N : ModuleCat.{0} A)
    (h1 : FiniteDimensional ℂ (R.X₁ ⟶ N)) (h2 : FiniteDimensional ℂ (R.X₂ ⟶ N)) :
    eulerForm ℂ M N =
      (Module.finrank ℂ (R.X₁ ⟶ N) : ℤ) - (Module.finrank ℂ (R.X₂ ⟶ N) : ℤ) :=
  @eulerForm_of_proj_res A _ _ R.toShort R.shortExact
    (@ModuleCat.projective_of_categoryTheory_projective A _ R.X₂ R.proj₂) N h1 h2

lemma eulerForm_pi_left {s : ℕ} {U : Fin s → ModuleCat.{0} A} (R : ∀ i, ProjRes A (U i))
    (N : ModuleCat.{0} A)
    (h1 : ∀ i, FiniteDimensional ℂ ((R i).X₁ ⟶ N))
    (h2 : ∀ i, FiniteDimensional ℂ ((R i).X₂ ⟶ N)) :
    eulerForm ℂ (ModuleCat.of A (∀ i : Fin s, U i)) N =
      ∑ i : Fin s, eulerForm ℂ (U i) N := by
  have hfd1 : FiniteDimensional ℂ ((ProjRes.pi R).X₁ ⟶ N) :=
    (piHomEquiv (fun i => (R i).X₁) N).symm.finiteDimensional
  have hfd2 : FiniteDimensional ℂ ((ProjRes.pi R).X₂ ⟶ N) :=
    (piHomEquiv (fun i => (R i).X₂) N).symm.finiteDimensional
  rw [(ProjRes.pi R).eulerForm_eq N hfd1 hfd2]
  change (Module.finrank ℂ (ModuleCat.of A (∀ i, (R i).X₁) ⟶ N) : ℤ) -
    (Module.finrank ℂ (ModuleCat.of A (∀ i, (R i).X₂) ⟶ N) : ℤ) = _
  rw [(piHomEquiv (fun i => (R i).X₁) N).finrank_eq,
    (piHomEquiv (fun i => (R i).X₂) N).finrank_eq,
    Module.finrank_pi_fintype ℂ, Module.finrank_pi_fintype ℂ,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => ((R i).eulerForm_eq N (h1 i) (h2 i)).symm

lemma eulerForm_pi_right {M : ModuleCat.{0} A} (R : ProjRes A M)
    {t : ℕ} (V : Fin t → ModuleCat.{0} A)
    (h1 : ∀ j, FiniteDimensional ℂ (R.X₁ ⟶ V j))
    (h2 : ∀ j, FiniteDimensional ℂ (R.X₂ ⟶ V j)) :
    eulerForm ℂ M (ModuleCat.of A (∀ j : Fin t, V j)) =
      ∑ j : Fin t, eulerForm ℂ M (V j) := by
  let Vpi : ModuleCat.{0} A := ModuleCat.of A (∀ j : Fin t, V j)
  have hfd1 : FiniteDimensional ℂ (R.X₁ ⟶ Vpi) := (homPiEquiv R.X₁ V).symm.finiteDimensional
  have hfd2 : FiniteDimensional ℂ (R.X₂ ⟶ Vpi) := (homPiEquiv R.X₂ V).symm.finiteDimensional
  rw [R.eulerForm_eq Vpi hfd1 hfd2,
    (homPiEquiv R.X₁ V).finrank_eq, (homPiEquiv R.X₂ V).finrank_eq,
    Module.finrank_pi_fintype ℂ, Module.finrank_pi_fintype ℂ,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (R.eulerForm_eq (V j) (h1 j) (h2 j)).symm

lemma ext1_pi_subsingleton {s t : ℕ} {U : Fin s → ModuleCat.{0} A} (R : ∀ i, ProjRes A (U i))
    (V : Fin t → ModuleCat.{0} A)
    (hsurj : ∀ i j, Function.Surjective (precompHom (R i).f (V j))) :
    Subsingleton (Ext (ModuleCat.of A (∀ i : Fin s, U i))
      (ModuleCat.of A (∀ j : Fin t, V j)) 1) := by
  have : Projective (ProjRes.pi R).toShort.X₂ :=
    @ModuleCat.projective_of_categoryTheory_projective A _ (ProjRes.pi R).X₂ (ProjRes.pi R).proj₂
  refine ext1_subsingleton_of_surj (ProjRes.pi R).shortExact _ fun u => ?_
  let uij : ∀ i j, (R i).X₁ ⟶ V j := fun i j =>
    ModuleCat.ofHom (LinearMap.single A (fun k => ((R k).X₁ : Type)) i) ≫
      u ≫ ModuleCat.ofHom (LinearMap.proj j)
  choose wij hwij using fun i j => hsurj i j (uij i j)
  let W : (ProjRes.pi R).X₂ ⟶ ModuleCat.of A (∀ j : Fin t, V j) :=
    ModuleCat.ofHom
      { toFun := fun y j => ∑ i : Fin s, (wij i j).hom (y i)
        map_add' := fun _ _ => funext fun _ => by simp [Finset.sum_add_distrib]
        map_smul' := fun _ _ => funext fun _ => by simp [Finset.smul_sum] }
  refine ⟨W, ?_⟩
  apply ModuleCat.hom_ext; apply LinearMap.ext
  intro (x : ∀ i : Fin s, (R i).X₁); funext j
  have hlhs : ∑ i : Fin s, (wij i j).hom (((R i).f).hom (x i)) =
      ∑ i : Fin s, (u.hom (LinearMap.single A (fun k => ((R k).X₁ : Type)) i (x i))) j :=
    Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hwij i j)) (x i)
  have hx : (∑ i : Fin s, LinearMap.single A (fun k => ((R k).X₁ : Type)) i (x i)) = x := by
    funext k; simp [Finset.sum_apply]
  have hrhs : ∑ i : Fin s, (u.hom (LinearMap.single A (fun k => ((R k).X₁ : Type)) i (x i))) j =
      (u.hom x) j := by
    let uh : (∀ k : Fin s, (R k).X₁) →ₗ[A] (∀ j : Fin t, V j) := u.hom
    have hmap : uh (∑ i : Fin s, LinearMap.single A (fun k => ((R k).X₁ : Type)) i (x i)) =
        ∑ i : Fin s, uh (LinearMap.single A (fun k => ((R k).X₁ : Type)) i (x i)) :=
      map_sum uh _ _
    rw [hx] at hmap
    exact (Finset.sum_apply j Finset.univ _).symm.trans (congrFun hmap.symm j)
  exact hlhs.trans hrhs

omit [Algebra ℂ A] in
lemma ProjRes.hasProjDimLE1 {M : ModuleCat.{0} A} (R : ProjRes A M) :
    HasProjectiveDimensionLE M 1 :=
  @hasProjDimLE1_of_proj_res A _ R.toShort R.shortExact
    (@ModuleCat.projective_of_categoryTheory_projective A _ R.X₁ R.proj₁)
    (@ModuleCat.projective_of_categoryTheory_projective A _ R.X₂ R.proj₂)

/-- Wrapper giving any left `A`-module its canonical `ℂ`-vector space structure. -/
def eigSpace (e : A) (M : Type) [AddCommGroup M] [Module A M] :
    @Submodule ℂ M _ _ (Module.restrictScalars ℂ A M) :=
  let _ : Module ℂ M := Module.restrictScalars ℂ A M
  { carrier := {x : M | e • x = x}
    zero_mem' := smul_zero e
    add_mem' := fun hx hy => by change e • _ = _; rw [smul_add, hx, hy]
    smul_mem' := fun c x hx => by
      change e • (algebraMap ℂ A c • x) = algebraMap ℂ A c • x
      rw [← mul_smul, ← Algebra.commutes, mul_smul]; exact congrArg _ hx }

noncomputable def eigRank (e : A) (M : Type) [AddCommGroup M] [Module A M] : ℕ :=
  let _ : Module ℂ M := Module.restrictScalars ℂ A M
  Module.finrank ℂ (eigSpace e M)

def idemSubmod (e : A) : Submodule A A := LinearMap.range (LinearMap.mulRight A e)

omit [Algebra ℂ A] in
lemma idem_projective (e : A) (he : e * e = e) : Module.Projective A (idemSubmod e) :=
  Module.Projective.of_split (Submodule.subtype _)
    { toFun := fun a => ⟨a * e, a, rfl⟩
      map_add' := fun a b => Subtype.ext (add_mul a b e)
      map_smul' := fun r a => Subtype.ext (mul_assoc r a e) }
    (by apply LinearMap.ext; rintro ⟨_, a, rfl⟩; apply Subtype.ext; change (a * e) * e = a * e; rw [mul_assoc, he])

lemma finrank_hom_idem (e : A) (he : e * e = e) (N : ModuleCat.{0} A) :
    Module.finrank ℂ (ModuleCat.of A (idemSubmod e) ⟶ N) = eigRank e N := by
  let _ : Module ℂ N := Module.restrictScalars ℂ A N
  refine LinearEquiv.finrank_eq
    { toFun := fun u => ⟨u.hom ⟨e, 1, one_mul e⟩, by
        change e • u.hom ⟨e, 1, one_mul e⟩ = u.hom ⟨e, 1, one_mul e⟩
        rw [← map_smul]; congr 1; exact Subtype.ext he⟩
      invFun := fun x => ModuleCat.ofHom
        { toFun := fun a => a.1 • x.1
          map_add' := fun a b => add_smul a.1 b.1 x.1
          map_smul' := fun r a => mul_smul r a.1 x.1 }
      left_inv := fun u => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, a, rfl⟩
        have ha : (⟨a * e, a, rfl⟩ : idemSubmod e) = (a * e) • ⟨e, 1, one_mul e⟩ :=
          Subtype.ext (by change a * e = (a * e) * e; rw [mul_assoc, he])
        change (a * e) • u.hom ⟨e, 1, one_mul e⟩ = u.hom ⟨a * e, a, rfl⟩
        exact (map_smul u.hom (a * e) ⟨e, 1, one_mul e⟩).symm.trans (congrArg u.hom ha.symm)
      right_inv := fun x => Subtype.ext x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma finiteDim_hom_idem (e : A) (he : e * e = e) (N : ModuleCat.{0} A)
    [FiniteDimensional ℂ A] [Module.Finite A N] :
    FiniteDimensional ℂ (ModuleCat.of A (idemSubmod e) ⟶ N) := by
  let _ : Module ℂ N := Module.restrictScalars ℂ A N
  have : IsScalarTower ℂ A N := IsScalarTower.restrictScalars ℂ A N
  have : FiniteDimensional ℂ N := Module.Finite.trans A N
  let ev : (ModuleCat.of A (idemSubmod e) ⟶ N) →ₗ[ℂ] N :=
    { toFun := fun u => u.hom ⟨e, 1, one_mul e⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective ev fun u v huv => ?_
  apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, a, rfl⟩
  have ha : (⟨a * e, a, rfl⟩ : idemSubmod e) = (a * e) • ⟨e, 1, one_mul e⟩ :=
    Subtype.ext (by change a * e = (a * e) * e; rw [mul_assoc, he])
  exact (congrArg u.hom ha).trans ((map_smul u.hom (a * e) _).trans
    ((congrArg ((a * e) • ·) huv).trans ((map_smul v.hom (a * e) _).symm.trans (congrArg v.hom ha.symm))))

lemma eig_iso_finrank (e : A) {M N : ModuleCat.{0} A} (iso : M ≅ N) :
    eigRank e M = eigRank e N := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A M
  let _ : Module ℂ N := Module.restrictScalars ℂ A N
  exact LinearEquiv.finrank_eq
    { toFun := fun x => ⟨iso.hom.hom x.1, by
        change e • iso.hom.hom x.1 = iso.hom.hom x.1
        rw [← map_smul]; exact congrArg iso.hom.hom x.2⟩
      invFun := fun y => ⟨iso.inv.hom y.1, by
        change e • iso.inv.hom y.1 = iso.inv.hom y.1
        rw [← map_smul]; exact congrArg iso.inv.hom y.2⟩
      left_inv := fun x => Subtype.ext (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp iso.hom_inv_id) x.1)
      right_inv := fun y => Subtype.ext (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp iso.inv_hom_id) y.1)
      map_add' := fun x y => Subtype.ext (map_add iso.hom.hom x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul iso.hom.hom (algebraMap ℂ A c) x.1) }

noncomputable def homCongrLeft {X Y : ModuleCat.{0} A}
    (e : X ≅ Y) (N : ModuleCat.{0} A) : (X ⟶ N) ≃ₗ[ℂ] (Y ⟶ N) where
  toFun u := e.inv ≫ u
  invFun v := e.hom ≫ v
  left_inv u := by simp
  right_inv v := by simp
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := by simp

noncomputable def prodHomEquiv (X Y N : ModuleCat.{0} A) :
    (ModuleCat.of A (X × Y) ⟶ N) ≃ₗ[ℂ] ((X ⟶ N) × (Y ⟶ N)) where
  toFun u := (ModuleCat.ofHom (LinearMap.inl A X Y) ≫ u, ModuleCat.ofHom (LinearMap.inr A X Y) ≫ u)
  invFun p := ModuleCat.ofHom (p.1.hom.coprod p.2.hom)
  left_inv u := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x, y⟩
    change u.hom (x, 0) + u.hom (0, y) = u.hom (x, y); rw [← map_add]; simp
  right_inv p := by
    apply Prod.ext <;> (apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isSimple_of_finrank_one (M : ModuleCat.{0} A)
    (h1 : @Module.finrank ℂ M _ _ (Module.restrictScalars ℂ A M) = 1) :
    IsSimpleModule A M := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A M
  have : FiniteDimensional ℂ M := Module.finite_of_finrank_eq_succ h1
  have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ h1
  suffices IsSimpleOrder (Submodule A M) from IsSimpleModule.mk
  refine ⟨fun U => ?_⟩
  let U' : Submodule ℂ M :=
    { carrier := U, zero_mem' := U.zero_mem, add_mem' := U.add_mem,
      smul_mem' := fun c _ hx => U.smul_mem (algebraMap ℂ A c) hx }
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h1 ▸ Submodule.finrank_le U') with h0 | h1'
  · left
    have hU' : U' = ⊥ := Submodule.finrank_eq_zero.mp h0
    ext x; exact ⟨fun hx => (Submodule.mem_bot ℂ).mp (hU' ▸ (hx : x ∈ U')),
      fun hx => hx.symm ▸ U.zero_mem⟩
  · right
    have hU' : U' = ⊤ := Submodule.eq_top_of_finrank_eq (h1'.trans h1.symm)
    ext x; exact ⟨fun _ => trivial, fun _ => (show x ∈ U' from hU' ▸ trivial)⟩

omit [Algebra ℂ A] in
lemma isIndec_of_isSimple (M : ModuleCat.{0} A) (hM : IsSimpleModule A M) :
    IsIndecomposableMod M :=
  ⟨by
    have := hM
    by_contra h
    have : Subsingleton M := not_nontrivial_iff_subsingleton.mp h
    exact false_of_nontrivial_of_subsingleton (Submodule A M), fun U V hUV => by
    rcases hM.eq_bot_or_eq_top U with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simpa using hUV.inf_eq_bot)⟩

omit [Algebra ℂ A] in
lemma not_isSimple_of_proper_submod {M : ModuleCat.{0} A} (U : Submodule A M)
    (hne : U ≠ ⊥) (hnt : U ≠ ⊤) : ¬ IsSimpleModule A M := fun h =>
  (h.eq_bot_or_eq_top U).elim hne hnt

open Classical in
lemma finrank_hom_simple (X Y : ModuleCat.{0} A)
    (hX : @Module.finrank ℂ X _ _ (Module.restrictScalars ℂ A X) = 1)
    (hY : @Module.finrank ℂ Y _ _ (Module.restrictScalars ℂ A Y) = 1)
    (hXs : IsSimpleModule A X) (hYs : IsSimpleModule A Y) :
    Module.finrank ℂ (X ⟶ Y) = if Nonempty (X ≅ Y) then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨e⟩
    let _ : Module ℂ X := Module.restrictScalars ℂ A X
    let _ : Module ℂ Y := Module.restrictScalars ℂ A Y
    have : Nontrivial X := Module.nontrivial_of_finrank_eq_succ hX
    have : FiniteDimensional ℂ Y := Module.finite_of_finrank_eq_succ hY
    obtain ⟨x, hx0⟩ := exists_ne (0 : X)
    let ev : (X ⟶ Y) →ₗ[ℂ] Y :=
      { toFun := fun f => f.hom x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ev := fun f g hfg => by
      have hk : x ∈ LinearMap.ker (f.hom - g.hom) := sub_eq_zero.mpr hfg
      have ht : LinearMap.ker (f.hom - g.hom) = ⊤ :=
        (hXs.eq_bot_or_eq_top _).resolve_left fun hb =>
          hx0 ((Submodule.mem_bot A).mp (show x ∈ (⊥ : Submodule A X) from hb ▸ hk))
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      exact sub_eq_zero.mp (show z ∈ LinearMap.ker (f.hom - g.hom) from ht ▸ trivial)
    have : FiniteDimensional ℂ (X ⟶ Y) := FiniteDimensional.of_injective ev hinj
    have : Nontrivial (X ⟶ Y) := ⟨e.hom, 0, fun h0 =>
      hx0 (e.toLinearEquiv.injective ((DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h0) x).trans
        (map_zero e.hom.hom).symm))⟩
    have hle : Module.finrank ℂ (X ⟶ Y) ≤ 1 := hY ▸ LinearMap.finrank_le_finrank_of_injective hinj
    have hpos : 0 < Module.finrank ℂ (X ⟶ Y) := Module.finrank_pos
    omega
  · have hsub : Subsingleton (X ⟶ Y) := ⟨fun f g => by
      by_contra hne
      let d : X →ₗ[A] Y := f.hom - g.hom
      have hker : LinearMap.ker d = ⊥ :=
        (hXs.eq_bot_or_eq_top _).resolve_right fun ht => hne (by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
          exact sub_eq_zero.mp (show d z = 0 from (show z ∈ LinearMap.ker d from ht ▸ trivial)))
      have hrg : LinearMap.range d = ⊤ :=
        (hYs.eq_bot_or_eq_top _).resolve_left fun hb => hne (by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
          have hz : d z ∈ (⊥ : Submodule A Y) := hb ▸ (⟨z, rfl⟩ : d z ∈ LinearMap.range d)
          exact sub_eq_zero.mp ((Submodule.mem_bot A).mp hz))
      exact h ⟨(LinearEquiv.ofBijective d
        ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrg⟩).toModuleIso⟩⟩
    exact Module.finrank_zero_of_subsingleton

lemma exists_indec_decomp [FiniteDimensional ℂ A] (M : ModuleCat.{0} A) [Module.Finite A M] :
    ∃ (k : ℕ) (W : Fin k → ModuleCat.{0} A),
      (∀ i, IsIndecomposableMod (W i)) ∧
      Nonempty (M ≅ ModuleCat.of A (∀ i : Fin k, W i)) := by
  suffices ∀ n : ℕ, ∀ (M : ModuleCat.{0} A), Module.Finite A M →
      @Module.finrank ℂ M _ _ (Module.restrictScalars ℂ A M) = n →
      ∃ (k : ℕ) (W : Fin k → ModuleCat.{0} A),
        (∀ i, IsIndecomposableMod (W i)) ∧
        Nonempty (M ≅ ModuleCat.of A (∀ i : Fin k, W i)) from
    this _ M inferInstance rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hfin hn
    let _ : Module ℂ M := Module.restrictScalars ℂ A M
    have : IsScalarTower ℂ A M := IsScalarTower.restrictScalars ℂ A M
    have : FiniteDimensional ℂ M := Module.Finite.trans A M
    by_cases hnt : Nontrivial M
    · by_cases hind : IsIndecomposableMod M
      · exact ⟨1, fun _ => M, fun _ => hind,
          ⟨(LinearEquiv.funUnique (Fin 1) A M).symm.toModuleIso⟩⟩
      · have hsplit : ∃ U V : Submodule A M, IsCompl U V ∧ U ≠ ⊥ ∧ V ≠ ⊥ := by
          by_contra h; apply hind; refine ⟨hnt, fun U V hUV => ?_⟩
          by_contra hne; push Not at hne; exact h ⟨U, V, hUV, hne.1, hne.2⟩
        obtain ⟨U, V, hUV, hUb, hVb⟩ := hsplit
        let eUV : (U × V) ≃ₗ[A] M := Submodule.prodEquivOfIsCompl U V hUV
        have hUfin : Module.Finite A U :=
          Module.Finite.of_surjective ((LinearMap.fst A U V).comp eUV.symm.toLinearMap)
            (Prod.fst_surjective.comp eUV.symm.surjective)
        have hVfin : Module.Finite A V :=
          Module.Finite.of_surjective ((LinearMap.snd A U V).comp eUV.symm.toLinearMap)
            (Prod.snd_surjective.comp eUV.symm.surjective)
        let U' : Submodule ℂ M := U.restrictScalars ℂ
        let V' : Submodule ℂ M := V.restrictScalars ℂ
        have hsum : Module.finrank ℂ U' + Module.finrank ℂ V' = n := by
          have hsup : U' ⊔ V' = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
            obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hUV.sup_eq_top.symm ▸ (trivial : x ∈ ⊤))
            exact Submodule.add_mem_sup (hu : u ∈ U') (hv : v ∈ V')
          have hinf : U' ⊓ V' = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hu, hv⟩ =>
            hUV.disjoint.le_bot ⟨hu, hv⟩
          have h := Submodule.finrank_sup_add_finrank_inf_eq U' V'
          rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at h
          exact h.symm.trans hn
        have hUpos : 0 < Module.finrank ℂ U' := by
          have : Nontrivial U' := Submodule.nontrivial_iff_ne_bot.mpr fun hb =>
            hUb ((Submodule.eq_bot_iff _).mpr fun x hx => (Submodule.mem_bot ℂ).mp (hb ▸ (hx : x ∈ U')))
          exact Module.finrank_pos
        have hVpos : 0 < Module.finrank ℂ V' := by
          have : Nontrivial V' := Submodule.nontrivial_iff_ne_bot.mpr fun hb =>
            hVb ((Submodule.eq_bot_iff _).mpr fun x hx => (Submodule.mem_bot ℂ).mp (hb ▸ (hx : x ∈ V')))
          exact Module.finrank_pos
        obtain ⟨k₁, W₁, hW₁, ⟨e₁⟩⟩ := ih (Module.finrank ℂ U') (by omega) (ModuleCat.of A U) hUfin rfl
        obtain ⟨k₂, W₂, hW₂, ⟨e₂⟩⟩ := ih (Module.finrank ℂ V') (by omega) (ModuleCat.of A V) hVfin rfl
        let Ws : Fin k₁ ⊕ Fin k₂ → ModuleCat.{0} A := Sum.elim W₁ W₂
        let W : Fin (k₁ + k₂) → ModuleCat.{0} A := Ws ∘ finSumFinEquiv.symm
        refine ⟨k₁ + k₂, W, fun i => by
          change IsIndecomposableMod (Ws (finSumFinEquiv.symm i))
          rcases finSumFinEquiv.symm i with j | j
          · exact hW₁ j
          · exact hW₂ j, ⟨?_⟩⟩
        let join1 : ((∀ i : Fin k₁, W₁ i) × (∀ j : Fin k₂, W₂ j)) ≃ₗ[A] (∀ s, Ws s) :=
          { toFun := fun p s => Sum.casesOn s p.1 p.2
            invFun := fun f => (fun i => f (Sum.inl i), fun j => f (Sum.inr j))
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun f => funext fun s => by cases s <;> rfl
            map_add' := fun _ _ => funext fun s => by cases s <;> rfl
            map_smul' := fun _ _ => funext fun s => by cases s <;> rfl }
        let join2 : (∀ s, Ws s) ≃ₗ[A] (∀ i : Fin (k₁ + k₂), W i) :=
          (LinearEquiv.piCongrLeft A (fun s => (Ws s : Type)) finSumFinEquiv.symm).symm
        exact (eUV.symm.trans ((e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv).trans
          (join1.trans join2))).toModuleIso
    · have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨0, Fin.elim0, fun i => i.elim0, ⟨({
        toFun := fun _ i => i.elim0, invFun := fun _ => 0,
        left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _,
        map_add' := fun _ _ => Subsingleton.elim _ _, map_smul' := fun _ _ => Subsingleton.elim _ _
      } : M ≃ₗ[A] (∀ i : Fin 0, (Fin.elim0 i : ModuleCat.{0} A))).toModuleIso⟩⟩

lemma exists_rel_compl {V : Type} [AddCommGroup V] [Module ℂ V] {P Q : Submodule ℂ V}
    (hPQ : P ≤ Q) : ∃ C : Submodule ℂ V, C ≤ Q ∧ Disjoint P C ∧ P ⊔ C = Q := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (P.comap Q.subtype)
  refine ⟨K.map Q.subtype, Submodule.map_subtype_le Q K, disjoint_iff.mpr ?_, ?_⟩
  · refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨hxP, ⟨y, hyQ⟩, hyK, rfl⟩
    have : (⟨y, hyQ⟩ : Q) ∈ P.comap Q.subtype ⊓ K := ⟨hxP, hyK⟩
    rw [hK.inf_eq_bot] at this
    exact congrArg Subtype.val this
  · refine le_antisymm (sup_le hPQ (Submodule.map_subtype_le Q K)) fun x hxQ => ?_
    obtain ⟨a, ha, k, hk, hak⟩ := Submodule.mem_sup.mp
      (hK.sup_eq_top.symm ▸ (trivial : (⟨x, hxQ⟩ : Q) ∈ ⊤))
    rw [← show a.1 + k.1 = x from congrArg Subtype.val hak]
    exact Submodule.add_mem_sup ha ⟨k, hk, rfl⟩

omit [Algebra ℂ A] in
lemma indec_of_only_trivial_idemp (M : ModuleCat.{0} A) [Nontrivial M]
    (hid : ∀ f : M →ₗ[A] M, f.comp f = f → f = 0 ∨ f = LinearMap.id) :
    IsIndecomposableMod M := by
  refine ⟨inferInstance, fun U V hUV => ?_⟩
  let e : (U × V) ≃ₗ[A] M := Submodule.prodEquivOfIsCompl U V hUV
  let p : M →ₗ[A] M := e.toLinearMap.comp
    ((LinearMap.inl A U V).comp ((LinearMap.fst A U V).comp e.symm.toLinearMap))
  have hp : p.comp p = p := by ext x; obtain ⟨⟨_, _⟩, rfl⟩ := e.surjective x; simp [p]
  rcases hid p hp with h0 | h1
  · left; refine (Submodule.eq_bot_iff _).mpr fun u hu => ?_
    have : p (e (⟨u, hu⟩, 0)) = 0 := by rw [h0]; rfl
    simpa [p] using this
  · right; refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    have : p (e (0, ⟨v, hv⟩)) = e (0, ⟨v, hv⟩) := by rw [h1]; rfl
    simpa [p] using this.symm

/-- Generic 3-vertex quiver carrier `(v0, v1, v2)`. -/
structure Triple (V0 V1 V2 : Type) where
  v0 : V0
  v1 : V1
  v2 : V2

lemma Triple.ext {V0 V1 V2 : Type} {x y : Triple V0 V1 V2}
    (h0 : x.v0 = y.v0) (h1 : x.v1 = y.v1) (h2 : x.v2 = y.v2) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

instance {V0 V1 V2 : Type} [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2] :
    AddCommGroup (Triple V0 V1 V2) where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2⟩
  neg x := ⟨-x.v0, -x.v1, -x.v2⟩
  sub x y := ⟨x.v0 - y.v0, x.v1 - y.v1, x.v2 - y.v2⟩
  nsmul n x := ⟨n • x.v0, n • x.v1, n • x.v2⟩
  zsmul n x := ⟨n • x.v0, n • x.v1, n • x.v2⟩
  add_assoc _ _ _ := Triple.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Triple.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Triple.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := Triple.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := Triple.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := Triple.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := Triple.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := Triple.ext (succ_nsmul _ n) (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := Triple.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := Triple.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := Triple.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
    (SubNegMonoid.zsmul_neg' n _)

@[local simp] lemma Triple.zero_v0 {V0 V1 V2 : Type} [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2] :
    (0 : Triple V0 V1 V2).v0 = 0 := rfl
@[local simp] lemma Triple.zero_v1 {V0 V1 V2 : Type} [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2] :
    (0 : Triple V0 V1 V2).v1 = 0 := rfl
@[local simp] lemma Triple.zero_v2 {V0 V1 V2 : Type} [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2] :
    (0 : Triple V0 V1 V2).v2 = 0 := rfl
@[local simp] lemma Triple.add_v0 {V0 V1 V2 : Type} [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2]
    (x y : Triple V0 V1 V2) : (x + y).v0 = x.v0 + y.v0 := rfl
@[local simp] lemma Triple.add_v1 {V0 V1 V2 : Type} [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2]
    (x y : Triple V0 V1 V2) : (x + y).v1 = x.v1 + y.v1 := rfl
@[local simp] lemma Triple.add_v2 {V0 V1 V2 : Type} [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2]
    (x y : Triple V0 V1 V2) : (x + y).v2 = x.v2 + y.v2 := rfl

/-- Direct-sum splitting criterion for an algebra with complete orthogonal idempotents `e 0, e 1, e 2`. -/
lemma split_three_idem (e : Fin 3 → A) (hidem : ∀ i, e i * e i = e i)
    (horth : ∀ {i j}, i ≠ j → e i * e j = 0) (hsum : e 0 + e 1 + e 2 = 1)
    (M : ModuleCat.{0} A)
    (W W' : ∀ i : Fin 3, letI := Module.restrictScalars ℂ A M; Submodule ℂ (eigSpace (e i) M))
    (hc : ∀ i, IsCompl (W i) (W' i))
    (hstab : ∀ (m : A) (z : M),
      (∀ i, (⟨e i • z, by change e i • _ = _; rw [← mul_smul, hidem]⟩ : eigSpace (e i) M) ∈ W i) →
      ∀ i, (⟨e i • (m • z), by change e i • _ = _; rw [← mul_smul, hidem]⟩ : eigSpace (e i) M) ∈ W i)
    (hstab' : ∀ (m : A) (z : M),
      (∀ i, (⟨e i • z, by change e i • _ = _; rw [← mul_smul, hidem]⟩ : eigSpace (e i) M) ∈ W' i) →
      ∀ i, (⟨e i • (m • z), by change e i • _ = _; rw [← mul_smul, hidem]⟩ : eigSpace (e i) M) ∈ W' i) :
    ∃ U V : Submodule A M, IsCompl U V ∧
      (U = ⊥ ↔ ∀ i, W i = ⊥) ∧ (V = ⊥ ↔ ∀ i, W' i = ⊥) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A M
  let pr : ∀ i : Fin 3, M → eigSpace (e i) M := fun i z =>
    ⟨e i • z, by change e i • (e i • z) = e i • z; rw [← mul_smul, hidem]⟩
  have hdec : ∀ z : M, e 0 • z + e 1 • z + e 2 • z = z := fun z => by
    rw [← add_smul, ← add_smul, hsum, one_smul]
  have hpr_sum : ∀ (x : ∀ i : Fin 3, eigSpace (e i) M) (i : Fin 3),
      pr i ((x 0).1 + (x 1).1 + (x 2).1) = x i := fun x i => by
    apply Subtype.ext
    change e i • ((x 0).1 + (x 1).1 + (x 2).1) = (x i).1
    have hk : ∀ j : Fin 3, e i • (x j).1 = if i = j then (x j).1 else 0 := fun j => by
      split_ifs with h
      · subst h; exact (x i).2
      · rw [← (x j).2, ← mul_smul, horth h, zero_smul]
    rw [smul_add, smul_add, hk 0, hk 1, hk 2]
    fin_cases i <;> simp
  let mkS : ∀ (B : ∀ i, Submodule ℂ (eigSpace (e i) M)),
      (∀ m z, (∀ i, pr i z ∈ B i) → ∀ i, pr i (m • z) ∈ B i) → Submodule A M := fun B hB =>
    { carrier := {z | ∀ i, pr i z ∈ B i}
      zero_mem' := fun i => by
        have : pr i 0 = 0 := Subtype.ext (smul_zero (e i))
        rw [this]; exact (B i).zero_mem
      add_mem' := fun {x y} hx hy i => by
        have h : pr i (x + y) = pr i x + pr i y := Subtype.ext (smul_add (e i) x y)
        rw [h]; exact (B i).add_mem (hx i) (hy i)
      smul_mem' := fun m z hz => hB m z hz }
  have hbot : ∀ B hB, mkS B hB = ⊥ ↔ ∀ i, B i = ⊥ := fun B hB => by
    refine ⟨fun hb i => (Submodule.eq_bot_iff _).mpr fun x hx => ?_, fun hb =>
      (Submodule.eq_bot_iff _).mpr fun z hz => ?_⟩
    · have hmem : x.1 ∈ mkS B hB := fun j => by
        by_cases hji : j = i
        · subst hji
          have : pr j x.1 = x := Subtype.ext x.2
          rw [this]; exact hx
        · have : pr j x.1 = 0 := Subtype.ext (by change e j • x.1 = 0; rw [← x.2, ← mul_smul, horth hji, zero_smul])
          rw [this]; exact (B j).zero_mem
      exact Subtype.ext ((Submodule.mem_bot A).mp (hb ▸ hmem))
    · rw [← hdec z]
      have h0 : ∀ i, e i • z = 0 := fun i =>
        congrArg Subtype.val ((Submodule.mem_bot ℂ).mp
          (show pr i z ∈ (⊥ : Submodule ℂ (eigSpace (e i) M)) from hb i ▸ hz i))
      rw [h0 0, h0 1, h0 2, add_zero, add_zero]
  refine ⟨mkS W hstab, mkS W' hstab',
    ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun z ⟨hu, hv⟩ => ?_),
     codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun z => ?_)⟩,
    hbot W hstab, hbot W' hstab'⟩
  · rw [← hdec z]
    have h0 : ∀ i, e i • z = 0 := fun i =>
      congrArg Subtype.val ((hc i).disjoint.le_bot ⟨hu i, hv i⟩)
    rw [h0 0, h0 1, h0 2, add_zero, add_zero]
  · have hsp : ∀ i, ∃ a ∈ W i, ∃ b ∈ W' i, a + b = pr i z := fun i =>
      Submodule.mem_sup.mp ((hc i).sup_eq_top.symm ▸ trivial)
    choose a ha b hb hab using hsp
    have hu : (a 0).1 + (a 1).1 + (a 2).1 ∈ mkS W hstab := fun i => by rw [hpr_sum a i]; exact ha i
    have hv : (b 0).1 + (b 1).1 + (b 2).1 ∈ mkS W' hstab' := fun i => by rw [hpr_sum b i]; exact hb i
    have htot : ((a 0).1 + (a 1).1 + (a 2).1) + ((b 0).1 + (b 1).1 + (b 2).1) = z := by
      have h0 : (a 0).1 + (b 0).1 = e 0 • z := congrArg Subtype.val (hab 0)
      have h1 : (a 1).1 + (b 1).1 = e 1 • z := congrArg Subtype.val (hab 1)
      have h2 : (a 2).1 + (b 2).1 = e 2 • z := congrArg Subtype.val (hab 2)
      have : ((a 0).1 + (b 0).1) + ((a 1).1 + (b 1).1) + ((a 2).1 + (b 2).1) = z := by
        rw [h0, h1, h2]; exact hdec z
      rw [← this]; abel
    rw [← htot]; exact Submodule.add_mem_sup hu hv

end Homological

/-! ### Part 2: The algebra `A₁ = ℂ(2 → 1 → 0)` (upper-triangular `3 × 3` complex matrices) -/

def A1Sub : Subalgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {m | m 1 0 = 0 ∧ m 2 0 = 0 ∧ m 2 1 = 0}
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, b1, b2, b3]
  one_mem' := by simp
  add_mem' := by rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩; simp [a1, a2, a3, b1, b2, b3]
  zero_mem' := by simp
  algebraMap_mem' := fun _ => by simp [Algebra.algebraMap_eq_smul_one]

abbrev A1 : Type := A1Sub

instance : FiniteDimensional ℂ A1 := inferInstance

def mkA1 (a00 a01 a02 a11 a12 a22 : ℂ) : A1 :=
  ⟨!![a00, a01, a02; 0, a11, a12; 0, 0, a22], ⟨rfl, rfl, rfl⟩⟩

def e1 : Fin 3 → A1
  | 0 => mkA1 1 0 0 0 0 0
  | 1 => mkA1 0 0 0 1 0 0
  | 2 => mkA1 0 0 0 0 0 1

def α1_01 : A1 := mkA1 0 1 0 0 0 0
def α1_12 : A1 := mkA1 0 0 0 0 1 0
def α1_02 : A1 := mkA1 0 0 1 0 0 0

lemma e1_idem (i : Fin 3) : e1 i * e1 i = e1 i := by
  fin_cases i <;> (apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
    simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three])

lemma e1_orth {i j : Fin 3} (h : i ≠ j) : e1 i * e1 j = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    (apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
      simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three])

lemma e1_sum : e1 0 + e1 1 + e1 2 = 1 := by
  apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [e1, mkA1]

abbrev rep1Mod {V0 V1 V2 : Type} [AddCommGroup V0] [Module ℂ V0]
    [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (f1 : V1 →ₗ[ℂ] V0) (f2 : V2 →ₗ[ℂ] V1) : Module A1 (Triple V0 V1 V2) where
  smul m v :=
    ⟨m.1 0 0 • v.v0 + m.1 0 1 • f1 v.v1 + m.1 0 2 • f1 (f2 v.v2),
     m.1 1 1 • v.v1 + m.1 1 2 • f2 v.v2,
     m.1 2 2 • v.v2⟩
  one_smul v := Triple.ext
    (show (1 : ℂ) • v.v0 + (0 : ℂ) • f1 v.v1 + (0 : ℂ) • f1 (f2 v.v2) = v.v0 by simp)
    (show (1 : ℂ) • v.v1 + (0 : ℂ) • f2 v.v2 = v.v1 by simp)
    (one_smul ℂ v.v2)
  mul_smul a b v := by
    rcases a with ⟨a, a1, a2, a3⟩; rcases b with ⟨b, b1, b2, b3⟩
    have m00 : (a * b) 0 0 = a 0 0 * b 0 0 := by simp [Matrix.mul_apply, Fin.sum_univ_three, b1, b2]
    have m01 : (a * b) 0 1 = a 0 0 * b 0 1 + a 0 1 * b 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_three, b3]
    have m02 : (a * b) 0 2 = a 0 0 * b 0 2 + a 0 1 * b 1 2 + a 0 2 * b 2 2 := by simp [Matrix.mul_apply, Fin.sum_univ_three]
    have m11 : (a * b) 1 1 = a 1 1 * b 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_three, a1, b3]
    have m12 : (a * b) 1 2 = a 1 1 * b 1 2 + a 1 2 * b 2 2 := by simp [Matrix.mul_apply, Fin.sum_univ_three, a1]
    have m22 : (a * b) 2 2 = a 2 2 * b 2 2 := by simp [Matrix.mul_apply, Fin.sum_univ_three, a2, a3]
    exact Triple.ext
      (show (a * b) 0 0 • v.v0 + (a * b) 0 1 • f1 v.v1 + (a * b) 0 2 • f1 (f2 v.v2) =
          a 0 0 • (b 0 0 • v.v0 + b 0 1 • f1 v.v1 + b 0 2 • f1 (f2 v.v2)) +
          a 0 1 • f1 (b 1 1 • v.v1 + b 1 2 • f2 v.v2) + a 0 2 • f1 (f2 (b 2 2 • v.v2)) by
        simp only [m00, m01, m02, map_add, map_smul, add_smul, smul_add, mul_smul]; abel)
      (show (a * b) 1 1 • v.v1 + (a * b) 1 2 • f2 v.v2 =
          a 1 1 • (b 1 1 • v.v1 + b 1 2 • f2 v.v2) + a 1 2 • f2 (b 2 2 • v.v2) by
        simp only [m11, m12, map_smul, add_smul, smul_add, mul_smul]; abel)
      (show (a * b) 2 2 • v.v2 = a 2 2 • (b 2 2 • v.v2) by rw [m22, mul_smul])
  smul_zero m := Triple.ext
    (show m.1 0 0 • (0 : V0) + m.1 0 1 • f1 0 + m.1 0 2 • f1 (f2 0) = 0 by simp)
    (show m.1 1 1 • (0 : V1) + m.1 1 2 • f2 0 = 0 by simp) (smul_zero _)
  smul_add m x y := Triple.ext
    (show m.1 0 0 • (x.v0 + y.v0) + m.1 0 1 • f1 (x.v1 + y.v1) + m.1 0 2 • f1 (f2 (x.v2 + y.v2)) =
        (m.1 0 0 • x.v0 + m.1 0 1 • f1 x.v1 + m.1 0 2 • f1 (f2 x.v2)) +
        (m.1 0 0 • y.v0 + m.1 0 1 • f1 y.v1 + m.1 0 2 • f1 (f2 y.v2)) by
      simp only [map_add, smul_add]; abel)
    (show m.1 1 1 • (x.v1 + y.v1) + m.1 1 2 • f2 (x.v2 + y.v2) =
        (m.1 1 1 • x.v1 + m.1 1 2 • f2 x.v2) + (m.1 1 1 • y.v1 + m.1 1 2 • f2 y.v2) by
      simp only [map_add, smul_add]; abel) (smul_add _ _ _)
  add_smul a b v := Triple.ext
    (show (a.1 0 0 + b.1 0 0) • v.v0 + (a.1 0 1 + b.1 0 1) • f1 v.v1 + (a.1 0 2 + b.1 0 2) • f1 (f2 v.v2) =
        (a.1 0 0 • v.v0 + a.1 0 1 • f1 v.v1 + a.1 0 2 • f1 (f2 v.v2)) +
        (b.1 0 0 • v.v0 + b.1 0 1 • f1 v.v1 + b.1 0 2 • f1 (f2 v.v2)) by
      simp only [add_smul]; abel)
    (show (a.1 1 1 + b.1 1 1) • v.v1 + (a.1 1 2 + b.1 1 2) • f2 v.v2 =
        (a.1 1 1 • v.v1 + a.1 1 2 • f2 v.v2) + (b.1 1 1 • v.v1 + b.1 1 2 • f2 v.v2) by
      simp only [add_smul]; abel) (add_smul _ _ _)
  zero_smul v := Triple.ext
    (show (0 : ℂ) • v.v0 + (0 : ℂ) • f1 v.v1 + (0 : ℂ) • f1 (f2 v.v2) = 0 by simp)
    (show (0 : ℂ) • v.v1 + (0 : ℂ) • f2 v.v2 = 0 by simp) (zero_smul ℂ v.v2)

def mkRep1 (V0 V1 V2 : Type) [AddCommGroup V0] [Module ℂ V0]
    [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (f1 : V1 →ₗ[ℂ] V0) (f2 : V2 →ₗ[ℂ] V1) : ModuleCat.{0} A1 :=
  @ModuleCat.of A1 _ (Triple V0 V1 V2) _ (rep1Mod f1 f2)

lemma mkRep1_finite {V0 V1 V2 : Type} [AddCommGroup V0] [Module ℂ V0] [FiniteDimensional ℂ V0]
    [AddCommGroup V1] [Module ℂ V1] [FiniteDimensional ℂ V1]
    [AddCommGroup V2] [Module ℂ V2] [FiniteDimensional ℂ V2]
    (f1 : V1 →ₗ[ℂ] V0) (f2 : V2 →ₗ[ℂ] V1) :
    Module.Finite A1 (mkRep1 V0 V1 V2 f1 f2) := by
  let M := mkRep1 V0 V1 V2 f1 f2
  let _ : Module ℂ M := Module.restrictScalars ℂ A1 M
  have : IsScalarTower ℂ A1 M := IsScalarTower.restrictScalars ℂ A1 M
  let eqv : (V0 × V1 × V2) ≃ₗ[ℂ] M :=
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩, invFun := fun x => (x.v0, x.v1, x.v2),
      left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl,
      map_add' := fun _ _ => rfl,
      map_smul' := fun c p => by
        have hc : (algebraMap ℂ A1 c).1 = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          rw [Algebra.algebraMap_eq_smul_one]; rfl
        exact Triple.ext
          (by change c • p.1 = (algebraMap ℂ A1 c).1 0 0 • p.1 + (algebraMap ℂ A1 c).1 0 1 • f1 p.2.1 +
                (algebraMap ℂ A1 c).1 0 2 • f1 (f2 p.2.2); simp [hc])
          (by change c • p.2.1 = (algebraMap ℂ A1 c).1 1 1 • p.2.1 + (algebraMap ℂ A1 c).1 1 2 • f2 p.2.2
              simp [hc])
          (by change c • p.2.2 = (algebraMap ℂ A1 c).1 2 2 • p.2.2; simp [hc]) }
  have : Module.Finite ℂ M := eqv.finiteDimensional
  exact Module.Finite.of_restrictScalars_finite ℂ A1 M

lemma mkRep1_eigRank {V0 V1 V2 : Type} [AddCommGroup V0] [Module ℂ V0]
    [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (f1 : V1 →ₗ[ℂ] V0) (f2 : V2 →ₗ[ℂ] V1) :
    eigRank (e1 0) (mkRep1 V0 V1 V2 f1 f2) = Module.finrank ℂ V0 ∧
    eigRank (e1 1) (mkRep1 V0 V1 V2 f1 f2) = Module.finrank ℂ V1 ∧
    eigRank (e1 2) (mkRep1 V0 V1 V2 f1 f2) = Module.finrank ℂ V2 := by
  let M := mkRep1 V0 V1 V2 f1 f2
  let _ : Module ℂ M := Module.restrictScalars ℂ A1 M
  refine ⟨LinearEquiv.finrank_eq (R := ℂ) (M := eigSpace (e1 0) M) (N := V0)
    { toFun := fun (x : eigSpace (e1 0) M) => x.1.v0
      invFun := fun v => ⟨⟨v, 0, 0⟩, Triple.ext (by change (1 : ℂ) • v + (0 : ℂ) • _ + (0 : ℂ) • _ = v; simp)
        (by change (0 : ℂ) • _ + (0 : ℂ) • _ = 0; simp) (zero_smul ℂ 0)⟩
      left_inv := fun ⟨⟨x0, x1, x2⟩, hx⟩ => Subtype.ext (Triple.ext rfl
        (by have h : (0 : ℂ) • x1 + (0 : ℂ) • f2 x2 = x1 := congrArg Triple.v1 hx; simpa using h)
        (by have h : (0 : ℂ) • x2 = x2 := congrArg Triple.v2 hx; simpa using h))
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change (algebraMap ℂ A1 c).1 0 0 • x.1.v0 + (algebraMap ℂ A1 c).1 0 1 • _ +
          (algebraMap ℂ A1 c).1 0 2 • _ = c • x.1.v0
        simp [Algebra.algebraMap_eq_smul_one] },
    LinearEquiv.finrank_eq (R := ℂ) (M := eigSpace (e1 1) M) (N := V1)
    { toFun := fun (x : eigSpace (e1 1) M) => x.1.v1
      invFun := fun v => ⟨⟨0, v, 0⟩, Triple.ext
        (by change (0 : ℂ) • _ + (0 : ℂ) • _ + (0 : ℂ) • _ = 0; simp)
        (by change (1 : ℂ) • v + (0 : ℂ) • _ = v; simp) (zero_smul ℂ 0)⟩
      left_inv := fun ⟨⟨x0, x1, x2⟩, hx⟩ => Subtype.ext (Triple.ext
        (by have h : (0 : ℂ) • x0 + (0 : ℂ) • f1 x1 + (0 : ℂ) • f1 (f2 x2) = x0 :=
              congrArg Triple.v0 hx; simpa using h) rfl
        (by have h : (0 : ℂ) • x2 = x2 := congrArg Triple.v2 hx; simpa using h))
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change (algebraMap ℂ A1 c).1 1 1 • x.1.v1 + (algebraMap ℂ A1 c).1 1 2 • _ = c • x.1.v1
        simp [Algebra.algebraMap_eq_smul_one] },
    LinearEquiv.finrank_eq (R := ℂ) (M := eigSpace (e1 2) M) (N := V2)
    { toFun := fun (x : eigSpace (e1 2) M) => x.1.v2
      invFun := fun v => ⟨⟨0, 0, v⟩, Triple.ext
        (by change (0 : ℂ) • _ + (0 : ℂ) • _ + (0 : ℂ) • _ = 0; simp)
        (by change (0 : ℂ) • _ + (0 : ℂ) • _ = 0; simp) (one_smul ℂ v)⟩
      left_inv := fun ⟨⟨x0, x1, x2⟩, hx⟩ => Subtype.ext (Triple.ext
        (by have h : (0 : ℂ) • x0 + (0 : ℂ) • f1 x1 + (0 : ℂ) • f1 (f2 x2) = x0 :=
              congrArg Triple.v0 hx; simpa using h)
        (by have h : (0 : ℂ) • x1 + (0 : ℂ) • f2 x2 = x1 :=
              congrArg Triple.v1 hx; simpa using h) rfl)
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change (algebraMap ℂ A1 c).1 2 2 • x.1.v2 = c • x.1.v2
        simp [Algebra.algebraMap_eq_smul_one] }⟩

def U1 : Fin 6 → ModuleCat.{0} A1
  | 0 => mkRep1 ℂ PUnit PUnit 0 0
  | 1 => mkRep1 PUnit ℂ PUnit 0 0
  | 2 => mkRep1 PUnit PUnit ℂ 0 0
  | 3 => mkRep1 ℂ ℂ PUnit LinearMap.id 0
  | 4 => mkRep1 PUnit ℂ ℂ 0 LinearMap.id
  | 5 => mkRep1 ℂ ℂ ℂ LinearMap.id LinearMap.id

def dimU1 : Fin 6 → Fin 3 → ℕ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 0]
  | 4 => ![0, 1, 1]
  | 5 => ![1, 1, 1]

lemma finite_U1 (k : Fin 6) : Module.Finite A1 (U1 k) := by
  fin_cases k <;> dsimp [U1] <;> exact mkRep1_finite _ _

lemma eigRank_U1 (k : Fin 6) (i : Fin 3) : eigRank (e1 i) (U1 k) = dimU1 k i := by
  have hc : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hp : Module.finrank ℂ PUnit.{1} = 0 := Module.finrank_zero_of_subsingleton
  fin_cases k
  · obtain ⟨h0, h1, h2⟩ := mkRep1_eigRank (0 : PUnit →ₗ[ℂ] ℂ) (0 : PUnit →ₗ[ℂ] PUnit)
    fin_cases i <;> [exact h0.trans hc; exact h1.trans hp; exact h2.trans hp]
  · obtain ⟨h0, h1, h2⟩ := mkRep1_eigRank (0 : ℂ →ₗ[ℂ] PUnit) (0 : PUnit →ₗ[ℂ] ℂ)
    fin_cases i <;> [exact h0.trans hp; exact h1.trans hc; exact h2.trans hp]
  · obtain ⟨h0, h1, h2⟩ := mkRep1_eigRank (0 : PUnit →ₗ[ℂ] PUnit) (0 : ℂ →ₗ[ℂ] PUnit)
    fin_cases i <;> [exact h0.trans hp; exact h1.trans hp; exact h2.trans hc]
  · obtain ⟨h0, h1, h2⟩ := mkRep1_eigRank (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (0 : PUnit →ₗ[ℂ] ℂ)
    fin_cases i <;> [exact h0.trans hc; exact h1.trans hc; exact h2.trans hp]
  · obtain ⟨h0, h1, h2⟩ := mkRep1_eigRank (0 : ℂ →ₗ[ℂ] PUnit) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    fin_cases i <;> [exact h0.trans hp; exact h1.trans hc; exact h2.trans hc]
  · obtain ⟨h0, h1, h2⟩ := mkRep1_eigRank (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    fin_cases i <;> [exact h0.trans hc; exact h1.trans hc; exact h2.trans hc]

def isoP1_0 : ModuleCat.of A1 (idemSubmod (e1 0)) ≅ U1 0 :=
  LinearEquiv.toModuleIso ({
      toFun := fun x => ⟨x.1.1 0 0, ⟨⟩, ⟨⟩⟩
      invFun := fun v => ⟨mkA1 v.v0 0 0 0 0 0, mkA1 v.v0 0 0 0 0 0, by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three]⟩
      left_inv := fun ⟨_, a, rfl⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext r s
        fin_cases r <;> fin_cases s <;>
          simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three, a.2.1, a.2.2.1]
      right_inv := fun ⟨_, ⟨⟩, ⟨⟩⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun m x => Triple.ext
        (by change (m.1 * x.1.1) 0 0 = m.1 0 0 * x.1.1 0 0 + m.1 0 1 * 0 + m.1 0 2 * 0
            rcases x with ⟨_, a, rfl⟩
            simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three, a.2.1, a.2.2.1]) rfl rfl } : (idemSubmod (e1 0) : Type) ≃ₗ[A1] (U1 0 : Type))

def isoP1_1 : ModuleCat.of A1 (idemSubmod (e1 1)) ≅ U1 3 :=
  LinearEquiv.toModuleIso ({
      toFun := fun x => ⟨x.1.1 0 1, x.1.1 1 1, ⟨⟩⟩
      invFun := fun v => ⟨mkA1 0 v.v0 0 v.v1 0 0, mkA1 0 v.v0 0 v.v1 0 0, by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three]⟩
      left_inv := fun ⟨_, a, rfl⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext r s
        fin_cases r <;> fin_cases s <;>
          simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three, a.2.2.2]
      right_inv := fun ⟨_, _, ⟨⟩⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun m x => Triple.ext
        (by change (m.1 * x.1.1) 0 1 = m.1 0 0 * x.1.1 0 1 + m.1 0 1 * x.1.1 1 1 + m.1 0 2 * 0
            simp [Matrix.mul_apply, Fin.sum_univ_three, x.1.2.2.2])
        (by change (m.1 * x.1.1) 1 1 = m.1 1 1 * x.1.1 1 1 + m.1 1 2 * 0
            simp [Matrix.mul_apply, Fin.sum_univ_three, m.2.1, x.1.2.2.2]) rfl } : (idemSubmod (e1 1) : Type) ≃ₗ[A1] (U1 3 : Type))

def isoP1_2 : ModuleCat.of A1 (idemSubmod (e1 2)) ≅ U1 5 :=
  LinearEquiv.toModuleIso ({
      toFun := fun x => ⟨x.1.1 0 2, x.1.1 1 2, x.1.1 2 2⟩
      invFun := fun v => ⟨mkA1 0 0 v.v0 0 v.v1 v.v2, mkA1 0 0 v.v0 0 v.v1 v.v2, by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three]⟩
      left_inv := fun ⟨_, a, rfl⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext r s
        fin_cases r <;> fin_cases s <;> simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three]
      right_inv := fun ⟨_, _, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun m x => Triple.ext
        (by change (m.1 * x.1.1) 0 2 = m.1 0 0 * x.1.1 0 2 + m.1 0 1 * x.1.1 1 2 + m.1 0 2 * x.1.1 2 2
            simp [Matrix.mul_apply, Fin.sum_univ_three])
        (by change (m.1 * x.1.1) 1 2 = m.1 1 1 * x.1.1 1 2 + m.1 1 2 * x.1.1 2 2
            simp [Matrix.mul_apply, Fin.sum_univ_three, m.2.1])
        (by change (m.1 * x.1.1) 2 2 = m.1 2 2 * x.1.1 2 2
            simp [Matrix.mul_apply, Fin.sum_univ_three, m.2.2.1, m.2.2.2]) } : (idemSubmod (e1 2) : Type) ≃ₗ[A1] (U1 5 : Type))

lemma proj_U1_0 : Module.Projective A1 (U1 0) := by
  have := idem_projective (e1 0) (e1_idem 0); exact Module.Projective.of_equiv isoP1_0.toLinearEquiv
lemma proj_U1_3 : Module.Projective A1 (U1 3) := by
  have := idem_projective (e1 1) (e1_idem 1); exact Module.Projective.of_equiv isoP1_1.toLinearEquiv
lemma proj_U1_5 : Module.Projective A1 (U1 5) := by
  have := idem_projective (e1 2) (e1_idem 2); exact Module.Projective.of_equiv isoP1_2.toLinearEquiv

def resU1 : (k : Fin 6) → ProjRes A1 (U1 k)
  | 0 => ProjRes.ofProjective (U1 0) proj_U1_0
  | 3 => ProjRes.ofProjective (U1 3) proj_U1_3
  | 5 => ProjRes.ofProjective (U1 5) proj_U1_5
  | 1 =>
    { X₁ := U1 0, X₂ := U1 3, proj₁ := proj_U1_0, proj₂ := proj_U1_3
      f := ModuleCat.ofHom (R := A1) (X := U1 0) (Y := U1 3)
        { toFun := fun v => ⟨v.v0, 0, ⟨⟩⟩
          map_add' := fun _ _ => Triple.ext rfl (add_zero 0).symm rfl
          map_smul' := fun m v => Triple.ext rfl
            (show (0 : ℂ) = m.1 1 1 * 0 + m.1 1 2 * 0 by ring) rfl }
      g := ModuleCat.ofHom (R := A1) (X := U1 3) (Y := U1 1)
        { toFun := fun v => ⟨⟨⟩, v.v1, ⟨⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      inj := fun _ _ h => Triple.ext (congrArg (fun z : Triple ℂ ℂ PUnit => z.v0) h) rfl rfl
      surj := fun w => ⟨⟨0, w.v1, ⟨⟩⟩, rfl⟩
      exact := fun v =>
        ⟨fun hv => ⟨⟨v.v0, ⟨⟩, ⟨⟩⟩, Triple.ext rfl (congrArg Triple.v1 hv).symm rfl⟩,
         fun ⟨_, hu⟩ => hu ▸ rfl⟩ }
  | 2 =>
    { X₁ := U1 3, X₂ := U1 5, proj₁ := proj_U1_3, proj₂ := proj_U1_5
      f := ModuleCat.ofHom (R := A1) (X := U1 3) (Y := U1 5)
        { toFun := fun v => ⟨v.v0, v.v1, 0⟩
          map_add' := fun _ _ => Triple.ext rfl rfl (add_zero 0).symm
          map_smul' := fun m v => Triple.ext rfl rfl (mul_zero _).symm }
      g := ModuleCat.ofHom (R := A1) (X := U1 5) (Y := U1 2)
        { toFun := fun v => ⟨⟨⟩, ⟨⟩, v.v2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      inj := fun _ _ h => Triple.ext (congrArg (fun z : Triple ℂ ℂ ℂ => z.v0) h) (congrArg (fun z : Triple ℂ ℂ ℂ => z.v1) h) rfl
      surj := fun w => ⟨⟨0, 0, w.v2⟩, rfl⟩
      exact := fun v =>
        ⟨fun hv => ⟨⟨v.v0, v.v1, ⟨⟩⟩, Triple.ext rfl rfl (congrArg Triple.v2 hv).symm⟩,
         fun ⟨_, hu⟩ => hu ▸ rfl⟩ }
  | 4 =>
    { X₁ := U1 0, X₂ := U1 5, proj₁ := proj_U1_0, proj₂ := proj_U1_5
      f := ModuleCat.ofHom (R := A1) (X := U1 0) (Y := U1 5)
        { toFun := fun v => ⟨v.v0, 0, 0⟩
          map_add' := fun _ _ => Triple.ext rfl (add_zero 0).symm (add_zero 0).symm
          map_smul' := fun m v => Triple.ext rfl
            (show (0 : ℂ) = m.1 1 1 * 0 + m.1 1 2 * 0 by ring) (mul_zero _).symm }
      g := ModuleCat.ofHom (R := A1) (X := U1 5) (Y := U1 4)
        { toFun := fun v => ⟨⟨⟩, v.v1, v.v2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      inj := fun _ _ h => Triple.ext (congrArg (fun z : Triple ℂ ℂ ℂ => z.v0) h) rfl rfl
      surj := fun w => ⟨⟨0, w.v1, w.v2⟩, rfl⟩
      exact := fun v =>
        ⟨fun hv => ⟨⟨v.v0, ⟨⟩, ⟨⟩⟩,
            Triple.ext rfl (congrArg Triple.v1 hv).symm (congrArg Triple.v2 hv).symm⟩,
         fun ⟨_, hu⟩ => hu ▸ rfl⟩ }

lemma finDim_resU1 (k : Fin 6) (N : ModuleCat.{0} A1) [Module.Finite A1 N] :
    FiniteDimensional ℂ ((resU1 k).X₁ ⟶ N) ∧ FiniteDimensional ℂ ((resU1 k).X₂ ⟶ N) := by
  have : FiniteDimensional ℂ (U1 0 ⟶ N) :=
    have := finiteDim_hom_idem (e1 0) (e1_idem 0) N; (homCongrLeft isoP1_0 N).finiteDimensional
  have : FiniteDimensional ℂ (U1 3 ⟶ N) :=
    have := finiteDim_hom_idem (e1 1) (e1_idem 1) N; (homCongrLeft isoP1_1 N).finiteDimensional
  have : FiniteDimensional ℂ (U1 5 ⟶ N) :=
    have := finiteDim_hom_idem (e1 2) (e1_idem 2) N; (homCongrLeft isoP1_2 N).finiteDimensional
  have hP : FiniteDimensional ℂ (ModuleCat.of A1 PUnit.{1} ⟶ N) := by
    have : Subsingleton (ModuleCat.of A1 PUnit.{1} ⟶ N) :=
      ⟨fun u v => by apply ModuleCat.hom_ext; ext ⟨⟩; exact (map_zero u.hom).trans (map_zero v.hom).symm⟩
    infer_instance
  match k with
  | 0 =>
    exact ⟨hP, ‹FiniteDimensional ℂ (U1 0 ⟶ N)›⟩
  | 1 =>
    exact ⟨‹FiniteDimensional ℂ (U1 0 ⟶ N)›, ‹FiniteDimensional ℂ (U1 3 ⟶ N)›⟩
  | 2 =>
    exact ⟨‹FiniteDimensional ℂ (U1 3 ⟶ N)›, ‹FiniteDimensional ℂ (U1 5 ⟶ N)›⟩
  | 3 =>
    exact ⟨hP, ‹FiniteDimensional ℂ (U1 3 ⟶ N)›⟩
  | 4 =>
    exact ⟨‹FiniteDimensional ℂ (U1 0 ⟶ N)›, ‹FiniteDimensional ℂ (U1 5 ⟶ N)›⟩
  | 5 =>
    exact ⟨hP, ‹FiniteDimensional ℂ (U1 5 ⟶ N)›⟩

lemma eulerForm_U1 (k : Fin 6) (N : ModuleCat.{0} A1) [Module.Finite A1 N] :
    eulerForm ℂ (U1 k) N =
      (dimU1 k 2 : ℤ) * (eigRank (e1 1) N : ℤ) +
      (dimU1 k 1 : ℤ) * (eigRank (e1 0) N : ℤ) -
      (dimU1 k 0 : ℤ) * (eigRank (e1 0) N : ℤ) -
      (dimU1 k 1 : ℤ) * (eigRank (e1 1) N : ℤ) -
      (dimU1 k 2 : ℤ) * (eigRank (e1 2) N : ℤ) := by
  obtain ⟨hfd1, hfd2⟩ := finDim_resU1 k N
  have hf0 : Module.finrank ℂ (U1 0 ⟶ N) = eigRank (e1 0) N :=
    (homCongrLeft isoP1_0 N).symm.finrank_eq.trans (finrank_hom_idem (e1 0) (e1_idem 0) N)
  have hf3 : Module.finrank ℂ (U1 3 ⟶ N) = eigRank (e1 1) N :=
    (homCongrLeft isoP1_1 N).symm.finrank_eq.trans (finrank_hom_idem (e1 1) (e1_idem 1) N)
  have hf5 : Module.finrank ℂ (U1 5 ⟶ N) = eigRank (e1 2) N :=
    (homCongrLeft isoP1_2 N).symm.finrank_eq.trans (finrank_hom_idem (e1 2) (e1_idem 2) N)
  have hfp : Module.finrank ℂ (ModuleCat.of A1 PUnit.{1} ⟶ N) = 0 := by
    have : Subsingleton (ModuleCat.of A1 PUnit.{1} ⟶ N) :=
      ⟨fun u v => by apply ModuleCat.hom_ext; ext ⟨⟩; exact (map_zero u.hom).trans (map_zero v.hom).symm⟩
    exact Module.finrank_zero_of_subsingleton
  match k with
  | 0 =>
    rw [(resU1 0).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (ModuleCat.of A1 PUnit.{1} ⟶ N) : ℤ) - (Module.finrank ℂ (U1 0 ⟶ N) : ℤ) = _
    rw [hfp, hf0]; dsimp [dimU1]; omega
  | 1 =>
    rw [(resU1 1).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (U1 0 ⟶ N) : ℤ) - (Module.finrank ℂ (U1 3 ⟶ N) : ℤ) = _
    rw [hf0, hf3]; dsimp [dimU1]; omega
  | 2 =>
    rw [(resU1 2).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (U1 3 ⟶ N) : ℤ) - (Module.finrank ℂ (U1 5 ⟶ N) : ℤ) = _
    rw [hf3, hf5]; dsimp [dimU1]; omega
  | 3 =>
    rw [(resU1 3).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (ModuleCat.of A1 PUnit.{1} ⟶ N) : ℤ) - (Module.finrank ℂ (U1 3 ⟶ N) : ℤ) = _
    rw [hfp, hf3]; dsimp [dimU1]; omega
  | 4 =>
    rw [(resU1 4).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (U1 0 ⟶ N) : ℤ) - (Module.finrank ℂ (U1 5 ⟶ N) : ℤ) = _
    rw [hf0, hf5]; dsimp [dimU1]; omega
  | 5 =>
    rw [(resU1 5).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (ModuleCat.of A1 PUnit.{1} ⟶ N) : ℤ) - (Module.finrank ℂ (U1 5 ⟶ N) : ℤ) = _
    rw [hfp, hf5]; dsimp [dimU1]; omega

def f1Map (M : ModuleCat.{0} A1) :
    letI := Module.restrictScalars ℂ A1 M
    eigSpace (e1 1) M →ₗ[ℂ] eigSpace (e1 0) M :=
  letI := Module.restrictScalars ℂ A1 M
  { toFun := fun x => ⟨α1_01 • x.1, by
      change e1 0 • (α1_01 • x.1) = α1_01 • x.1; rw [← mul_smul]; congr 1
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
        simp [e1, α1_01, mkA1, Matrix.mul_apply, Fin.sum_univ_three]⟩
    map_add' := fun x y => Subtype.ext (smul_add α1_01 x.1 y.1)
    map_smul' := fun c x => Subtype.ext (by
      change α1_01 • (algebraMap ℂ A1 c • x.1) = algebraMap ℂ A1 c • (α1_01 • x.1)
      rw [← mul_smul, ← Algebra.commutes, mul_smul]) }

def f2Map (M : ModuleCat.{0} A1) :
    letI := Module.restrictScalars ℂ A1 M
    eigSpace (e1 2) M →ₗ[ℂ] eigSpace (e1 1) M :=
  letI := Module.restrictScalars ℂ A1 M
  { toFun := fun x => ⟨α1_12 • x.1, by
      change e1 1 • (α1_12 • x.1) = α1_12 • x.1; rw [← mul_smul]; congr 1
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
        simp [e1, α1_12, mkA1, Matrix.mul_apply, Fin.sum_univ_three]⟩
    map_add' := fun x y => Subtype.ext (smul_add α1_12 x.1 y.1)
    map_smul' := fun c x => Subtype.ext (by
      change α1_12 • (algebraMap ℂ A1 c • x.1) = algebraMap ℂ A1 c • (α1_12 • x.1)
      rw [← mul_smul, ← Algebra.commutes, mul_smul]) }

lemma a1_split (M : ModuleCat.{0} A1)
    (W0 W0' : letI := Module.restrictScalars ℂ A1 M; Submodule ℂ (eigSpace (e1 0) M))
    (W1 W1' : letI := Module.restrictScalars ℂ A1 M; Submodule ℂ (eigSpace (e1 1) M))
    (W2 W2' : letI := Module.restrictScalars ℂ A1 M; Submodule ℂ (eigSpace (e1 2) M))
    (hc0 : IsCompl W0 W0') (hc1 : IsCompl W1 W1') (hc2 : IsCompl W2 W2')
    (h10 : ∀ x ∈ W1, f1Map M x ∈ W0) (h21 : ∀ x ∈ W2, f2Map M x ∈ W1)
    (h10' : ∀ x ∈ W1', f1Map M x ∈ W0') (h21' : ∀ x ∈ W2', f2Map M x ∈ W1') :
    ∃ U V : Submodule A1 M, IsCompl U V ∧
      (U = ⊥ ↔ W0 = ⊥ ∧ W1 = ⊥ ∧ W2 = ⊥) ∧ (V = ⊥ ↔ W0' = ⊥ ∧ W1' = ⊥ ∧ W2' = ⊥) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A1 M
  let fam : ∀ (A0 : Submodule ℂ (eigSpace (e1 0) M)) (A1s : Submodule ℂ (eigSpace (e1 1) M))
      (A2s : Submodule ℂ (eigSpace (e1 2) M)) (i : Fin 3), Submodule ℂ (eigSpace (e1 i) M)
    | A0, _, _, 0 => A0 | _, A1s, _, 1 => A1s | _, _, A2s, 2 => A2s
  have hst : ∀ A0 A1s A2s (p10 : ∀ x ∈ A1s, f1Map M x ∈ A0) (p21 : ∀ x ∈ A2s, f2Map M x ∈ A1s)
      (m : A1) (z : M),
      (∀ i, (⟨e1 i • z, by change e1 i • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 i) M) ∈ fam A0 A1s A2s i) →
      ∀ i, (⟨e1 i • (m • z), by change e1 i • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 i) M) ∈ fam A0 A1s A2s i := by
    intro A0 A1s A2s p10 p21 m z hz i
    let z0 : eigSpace (e1 0) M := ⟨e1 0 • z, by change e1 0 • _ = _; rw [← mul_smul, e1_idem]⟩
    let z1 : eigSpace (e1 1) M := ⟨e1 1 • z, by change e1 1 • _ = _; rw [← mul_smul, e1_idem]⟩
    let z2 : eigSpace (e1 2) M := ⟨e1 2 • z, by change e1 2 • _ = _; rw [← mul_smul, e1_idem]⟩
    fin_cases i
    · have hm : e1 0 * m = m.1 0 0 • e1 0 + m.1 0 1 • (α1_01 * e1 1) +
          m.1 0 2 • (α1_01 * (α1_12 * e1 2)) := by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e1, α1_01, α1_12, mkA1, Matrix.mul_apply, Fin.sum_univ_three]
      have hq : (⟨e1 0 • (m • z), by change e1 0 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 0) M) =
          m.1 0 0 • z0 + m.1 0 1 • f1Map M z1 + m.1 0 2 • f1Map M (f2Map M z2) := by
        apply Subtype.ext; change e1 0 • (m • z) = _
        rw [← mul_smul, hm, add_smul, add_smul]; simp only [Algebra.smul_def, mul_smul]; rfl
      change (⟨e1 0 • (m • z), _⟩ : eigSpace (e1 0) M) ∈ A0; rw [hq]; exact A0.add_mem (A0.add_mem (A0.smul_mem _ (hz 0))
        (A0.smul_mem _ (p10 z1 (hz 1)))) (A0.smul_mem _ (p10 _ (p21 z2 (hz 2))))
    · have hm : e1 1 * m = m.1 1 1 • e1 1 + m.1 1 2 • (α1_12 * e1 2) := by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e1, α1_12, mkA1, Matrix.mul_apply, Fin.sum_univ_three, m.2.1]
      have hq : (⟨e1 1 • (m • z), by change e1 1 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 1) M) =
          m.1 1 1 • z1 + m.1 1 2 • f2Map M z2 := by
        apply Subtype.ext; change e1 1 • (m • z) = _
        rw [← mul_smul, hm, add_smul]; simp only [Algebra.smul_def, mul_smul]; rfl
      change (⟨e1 1 • (m • z), _⟩ : eigSpace (e1 1) M) ∈ A1s; rw [hq]; exact A1s.add_mem (A1s.smul_mem _ (hz 1)) (A1s.smul_mem _ (p21 z2 (hz 2)))
    · have hm : e1 2 * m = m.1 2 2 • e1 2 := by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three, m.2.2.1, m.2.2.2]
      have hq : (⟨e1 2 • (m • z), by change e1 2 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 2) M) =
          m.1 2 2 • z2 := by
        apply Subtype.ext; change e1 2 • (m • z) = _
        rw [← mul_smul, hm, Algebra.smul_def, mul_smul]; rfl
      change (⟨e1 2 • (m • z), _⟩ : eigSpace (e1 2) M) ∈ A2s; rw [hq]; exact A2s.smul_mem _ (hz 2)
  obtain ⟨U, V, hUV, hUb, hVb⟩ := split_three_idem e1 e1_idem e1_orth e1_sum M
    (fam W0 W1 W2) (fam W0' W1' W2') (fun i => by fin_cases i <;> assumption)
    (hst W0 W1 W2 h10 h21) (hst W0' W1' W2' h10' h21')
  exact ⟨U, V, hUV,
    hUb.trans ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i => by fin_cases i <;> assumption⟩,
    hVb.trans ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i => by fin_cases i <;> assumption⟩⟩

lemma a1_iso_of_basis (M : ModuleCat.{0} A1) (k : Fin 6)
    (v0 : eigSpace (e1 0) M) (v1 : eigSpace (e1 1) M) (v2 : eigSpace (e1 2) M)
    (hs0 : letI := Module.restrictScalars ℂ A1 M; Submodule.span ℂ ({v0} : Set _) = ⊤)
    (hs1 : letI := Module.restrictScalars ℂ A1 M; Submodule.span ℂ ({v1} : Set _) = ⊤)
    (hs2 : letI := Module.restrictScalars ℂ A1 M; Submodule.span ℂ ({v2} : Set _) = ⊤)
    (hn0 : dimU1 k 0 = 1 → v0 ≠ 0) (hz0 : dimU1 k 0 = 0 → v0 = 0)
    (hn1 : dimU1 k 1 = 1 → v1 ≠ 0) (hz1 : dimU1 k 1 = 0 → v1 = 0)
    (hn2 : dimU1 k 2 = 1 → v2 ≠ 0) (hz2 : dimU1 k 2 = 0 → v2 = 0)
    (hf1 : f1Map M v1 = if dimU1 k 0 = 1 ∧ dimU1 k 1 = 1 then v0 else 0)
    (hf2 : f2Map M v2 = if dimU1 k 1 = 1 ∧ dimU1 k 2 = 1 then v1 else 0) :
    Nonempty (M ≅ U1 k) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A1 M
  have hsum : ∀ z : M, e1 0 • z + e1 1 • z + e1 2 • z = z := fun z => by
    rw [← add_smul, ← add_smul, e1_sum, one_smul]
  have h02 : ∀ x : eigSpace (e1 2) M, α1_02 • x.1 = (f1Map M (f2Map M x)).1 := fun x => by
    change α1_02 • x.1 = α1_01 • (α1_12 • x.1); rw [← mul_smul]; congr 1
    apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
      simp [α1_02, α1_01, α1_12, mkA1, Matrix.mul_apply, Fin.sum_univ_three]
  have hsmul : ∀ (m : A1) (a0 a1 a2 : ℂ),
      m • ((a0 • v0).1 + (a1 • v1).1 + (a2 • v2).1) =
        ((m.1 0 0 * a0) • v0 + (m.1 0 1 * a1) • f1Map M v1 +
          (m.1 0 2 * a2) • f1Map M (f2Map M v2)).1 +
        ((m.1 1 1 * a1) • v1 + (m.1 1 2 * a2) • f2Map M v2).1 +
        ((m.1 2 2 * a2) • v2).1 := by
    intro m a0 a1 a2
    have he0 : m * e1 0 = m.1 0 0 • e1 0 := by
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
        simp [e1, mkA1, Matrix.mul_apply, Fin.sum_univ_three, m.2.1, m.2.2.1]
    have he1 : m * e1 1 = m.1 0 1 • α1_01 + m.1 1 1 • e1 1 := by
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
        simp [e1, α1_01, mkA1, Matrix.mul_apply, Fin.sum_univ_three, m.2.2.2]
    have he2 : m * e1 2 = m.1 0 2 • α1_02 + m.1 1 2 • α1_12 + m.1 2 2 • e1 2 := by
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
        simp [e1, α1_02, α1_12, mkA1, Matrix.mul_apply, Fin.sum_univ_three]
    have hx0 : m • (a0 • v0).1 = ((m.1 0 0 * a0) • v0).1 := by
      rw [← (a0 • v0).2, ← mul_smul, he0, Algebra.smul_def, mul_smul, (a0 • v0).2, mul_smul]; rfl
    have hx1 : m • (a1 • v1).1 = ((m.1 0 1 * a1) • f1Map M v1).1 + ((m.1 1 1 * a1) • v1).1 := by
      rw [← (a1 • v1).2, ← mul_smul, he1, add_smul, Algebra.smul_def, Algebra.smul_def,
        mul_smul, mul_smul, (a1 • v1).2, mul_smul, mul_smul, ← map_smul]; rfl
    have hx2 : m • (a2 • v2).1 = ((m.1 0 2 * a2) • f1Map M (f2Map M v2)).1 +
        ((m.1 1 2 * a2) • f2Map M v2).1 + ((m.1 2 2 * a2) • v2).1 := by
      rw [← (a2 • v2).2, ← mul_smul, he2, add_smul, add_smul]
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_smul, mul_smul, mul_smul,
        (a2 • v2).2, h02 (a2 • v2)]
      change (m.1 0 2 • f1Map M (f2Map M (a2 • v2))).1 + (m.1 1 2 • f2Map M (a2 • v2)).1 +
        (m.1 2 2 • (a2 • v2)).1 = _
      simp only [map_smul, mul_smul]
    rw [smul_add, smul_add, hx0, hx1, hx2]; simp only [Submodule.coe_add]; abel
  have hpr : ∀ (x0 : eigSpace (e1 0) M) (x1 : eigSpace (e1 1) M) (x2 : eigSpace (e1 2) M),
      e1 0 • (x0.1 + x1.1 + x2.1) = x0.1 ∧
      e1 1 • (x0.1 + x1.1 + x2.1) = x1.1 ∧
      e1 2 • (x0.1 + x1.1 + x2.1) = x2.1 := fun x0 x1 x2 =>
    ⟨by rw [smul_add, smul_add, x0.2,
          show e1 0 • x1.1 = 0 by rw [← x1.2, ← mul_smul, e1_orth (by omega), zero_smul],
          show e1 0 • x2.1 = 0 by rw [← x2.2, ← mul_smul, e1_orth (by omega), zero_smul],
          add_zero, add_zero],
     by rw [smul_add, smul_add, x1.2,
          show e1 1 • x0.1 = 0 by rw [← x0.2, ← mul_smul, e1_orth (by omega), zero_smul],
          show e1 1 • x2.1 = 0 by rw [← x2.2, ← mul_smul, e1_orth (by omega), zero_smul],
          zero_add, add_zero],
     by rw [smul_add, smul_add, x2.2,
          show e1 2 • x0.1 = 0 by rw [← x0.2, ← mul_smul, e1_orth (by omega), zero_smul],
          show e1 2 • x1.1 = 0 by rw [← x1.2, ← mul_smul, e1_orth (by omega), zero_smul],
          zero_add, zero_add]⟩
  choose c0 hc0 using fun z : M => Submodule.mem_span_singleton.mp
    (hs0 ▸ (trivial : (⟨e1 0 • z, by change e1 0 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 0) M) ∈ ⊤))
  choose c1 hc1 using fun z : M => Submodule.mem_span_singleton.mp
    (hs1 ▸ (trivial : (⟨e1 1 • z, by change e1 1 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 1) M) ∈ ⊤))
  choose c2 hc2 using fun z : M => Submodule.mem_span_singleton.mp
    (hs2 ▸ (trivial : (⟨e1 2 • z, by change e1 2 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 2) M) ∈ ⊤))
  have hc0v : ∀ z, (c0 z • v0).1 = e1 0 • z := fun z => congrArg Subtype.val (hc0 z)
  have hc1v : ∀ z, (c1 z • v1).1 = e1 1 • z := fun z => congrArg Subtype.val (hc1 z)
  have hc2v : ∀ z, (c2 z • v2).1 = e1 2 • z := fun z => congrArg Subtype.val (hc2 z)
  let mkAdd : ∀ (a0 b0 a1 b1 a2 b2 : ℂ),
      (((a0 + b0) • v0).1 + ((a1 + b1) • v1).1 + ((a2 + b2) • v2).1) =
      ((a0 • v0).1 + (a1 • v1).1 + (a2 • v2).1) + ((b0 • v0).1 + (b1 • v1).1 + (b2 • v2).1) :=
    fun _ _ _ _ _ _ => by simp only [add_smul, Submodule.coe_add]; abel
  fin_cases k
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U1 0) => (w.v0 • v0).1 + ((0 : ℂ) • v1).1 + ((0 : ℂ) • v2).1
        invFun := fun z => ⟨c0 z, ⟨⟩, ⟨⟩⟩
        left_inv := fun ⟨a, ⟨⟩, ⟨⟩⟩ => Triple.ext
          (smul_left_injective ℂ (hn0 rfl) (Subtype.ext ((hc0v _).trans (hpr _ _ _).1))) rfl rfl
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc1v z, ← hc2v z]
          simp [hc0v z, hz1 rfl, hz2 rfl]
        map_add' := fun u w => by
          have h := mkAdd u.v0 w.v0 0 0 0 0; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv : (m • w).v0 = m.1 0 0 * w.v0 := by
            change m.1 0 0 * w.v0 + m.1 0 1 * 0 + m.1 0 2 * 0 = _; ring
          exact (congrArg (fun c : ℂ => (c • v0).1 + ((0 : ℂ) • v1).1 + ((0 : ℂ) • v2).1) hv).trans
            (by simpa [hf1, hf2, dimU1] using (hsmul m w.v0 0 0).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U1 1) => ((0 : ℂ) • v0).1 + (w.v1 • v1).1 + ((0 : ℂ) • v2).1
        invFun := fun z => ⟨⟨⟩, c1 z, ⟨⟩⟩
        left_inv := fun ⟨⟨⟩, a, ⟨⟩⟩ => Triple.ext rfl
          (smul_left_injective ℂ (hn1 rfl) (Subtype.ext ((hc1v _).trans (hpr _ _ _).2.1))) rfl
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc0v z, ← hc2v z]
          simp [hc1v z, hz0 rfl, hz2 rfl]
        map_add' := fun u w => by
          have h := mkAdd 0 0 u.v1 w.v1 0 0; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv : (m • w).v1 = m.1 1 1 * w.v1 := by
            change m.1 1 1 * w.v1 + m.1 1 2 * 0 = _; ring
          exact (congrArg (fun c : ℂ => ((0 : ℂ) • v0).1 + (c • v1).1 + ((0 : ℂ) • v2).1) hv).trans
            (by simpa [hf1, hf2, dimU1] using (hsmul m 0 w.v1 0).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U1 2) => ((0 : ℂ) • v0).1 + ((0 : ℂ) • v1).1 + (w.v2 • v2).1
        invFun := fun z => ⟨⟨⟩, ⟨⟩, c2 z⟩
        left_inv := fun ⟨⟨⟩, ⟨⟩, a⟩ => Triple.ext rfl rfl
          (smul_left_injective ℂ (hn2 rfl) (Subtype.ext ((hc2v _).trans (hpr _ _ _).2.2)))
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc0v z, ← hc1v z]
          simp [hc2v z, hz0 rfl, hz1 rfl]
        map_add' := fun u w => by
          have h := mkAdd 0 0 0 0 u.v2 w.v2; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv : (m • w).v2 = m.1 2 2 * w.v2 := rfl
          exact (congrArg (fun c : ℂ => ((0 : ℂ) • v0).1 + ((0 : ℂ) • v1).1 + (c • v2).1) hv).trans
            (by simpa [hf1, hf2, dimU1] using (hsmul m 0 0 w.v2).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U1 3) => (w.v0 • v0).1 + (w.v1 • v1).1 + ((0 : ℂ) • v2).1
        invFun := fun z => ⟨c0 z, c1 z, ⟨⟩⟩
        left_inv := fun ⟨a0, a1, ⟨⟩⟩ => Triple.ext
          (smul_left_injective ℂ (hn0 rfl) (Subtype.ext ((hc0v _).trans (hpr _ _ _).1)))
          (smul_left_injective ℂ (hn1 rfl) (Subtype.ext ((hc1v _).trans (hpr _ _ _).2.1))) rfl
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc2v z]
          simp [hc0v z, hc1v z, hz2 rfl]
        map_add' := fun u w => by
          have h := mkAdd u.v0 w.v0 u.v1 w.v1 0 0; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv0 : (m • w).v0 = m.1 0 0 * w.v0 + m.1 0 1 * w.v1 := by
            change m.1 0 0 * w.v0 + m.1 0 1 * w.v1 + m.1 0 2 * 0 = _; ring
          have hv1 : (m • w).v1 = m.1 1 1 * w.v1 := by
            change m.1 1 1 * w.v1 + m.1 1 2 * 0 = _; ring
          exact (congrArg₂ (fun c0 c1 : ℂ => (c0 • v0).1 + (c1 • v1).1 + ((0 : ℂ) • v2).1) hv0 hv1).trans
            (by simpa [hf1, hf2, dimU1, add_smul] using (hsmul m w.v0 w.v1 0).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U1 4) => ((0 : ℂ) • v0).1 + (w.v1 • v1).1 + (w.v2 • v2).1
        invFun := fun z => ⟨⟨⟩, c1 z, c2 z⟩
        left_inv := fun ⟨⟨⟩, a1, a2⟩ => Triple.ext rfl
          (smul_left_injective ℂ (hn1 rfl) (Subtype.ext ((hc1v _).trans (hpr _ _ _).2.1)))
          (smul_left_injective ℂ (hn2 rfl) (Subtype.ext ((hc2v _).trans (hpr _ _ _).2.2)))
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc0v z]
          simp [hc1v z, hc2v z, hz0 rfl]
        map_add' := fun u w => by
          have h := mkAdd 0 0 u.v1 w.v1 u.v2 w.v2; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv1 : (m • w).v1 = m.1 1 1 * w.v1 + m.1 1 2 * w.v2 := rfl
          have hv2 : (m • w).v2 = m.1 2 2 * w.v2 := rfl
          exact (congrArg₂ (fun c1 c2 : ℂ => ((0 : ℂ) • v0).1 + (c1 • v1).1 + (c2 • v2).1) hv1 hv2).trans
            (by simpa [hf1, hf2, dimU1, add_smul] using (hsmul m 0 w.v1 w.v2).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U1 5) => (w.v0 • v0).1 + (w.v1 • v1).1 + (w.v2 • v2).1
        invFun := fun z => ⟨c0 z, c1 z, c2 z⟩
        left_inv := fun ⟨a0, a1, a2⟩ => Triple.ext
          (smul_left_injective ℂ (hn0 rfl) (Subtype.ext ((hc0v _).trans (hpr _ _ _).1)))
          (smul_left_injective ℂ (hn1 rfl) (Subtype.ext ((hc1v _).trans (hpr _ _ _).2.1)))
          (smul_left_injective ℂ (hn2 rfl) (Subtype.ext ((hc2v _).trans (hpr _ _ _).2.2)))
        right_inv := fun z => by dsimp only; rw [hc0v z, hc1v z, hc2v z, hsum]
        map_add' := fun u w => mkAdd u.v0 w.v0 u.v1 w.v1 u.v2 w.v2
        map_smul' := fun m w => by
          have hv0 : (m • w).v0 = m.1 0 0 * w.v0 + m.1 0 1 * w.v1 + m.1 0 2 * w.v2 := rfl
          have hv1 : (m • w).v1 = m.1 1 1 * w.v1 + m.1 1 2 * w.v2 := rfl
          have hv2 : (m • w).v2 = m.1 2 2 * w.v2 := rfl
          have t1 := congrArg₂ (fun c0 c1 : ℂ => (c0 • v0).1 + (c1 • v1).1) hv0 hv1
          exact (congrArg₂ (· + ·) t1 (congrArg (fun c2 : ℂ => (c2 • v2).1) hv2)).trans
            (by simpa [hf1, hf2, dimU1, add_smul] using (hsmul m w.v0 w.v1 w.v2).symm) }).symm⟩

lemma f01_ne : (0 : ℕ) = 1 → False := fun h => by cases h
lemma f10_ne : (1 : ℕ) = 0 → False := fun h => by cases h

lemma a1_classify_indec_noV2 (M : ModuleCat.{0} A1) (hind : IsIndecomposableMod M)
    (hV2 : (⊤ : Submodule ℂ (eigSpace (e1 2) M)) = ⊥) :
    ∃ k : Fin 6, Nonempty (M ≅ U1 k) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A1 M
  let f1 := f1Map M
  have sp0 : ∀ {V : Type} [AddCommGroup V] [Module ℂ V],
      (⊤ : Submodule ℂ V) = ⊥ → Submodule.span ℂ ({(0 : V)} : Set V) = ⊤ :=
    fun h => top_unique (h ▸ bot_le)
  by_cases hK1 : LinearMap.ker f1 ≠ ⊥
  · obtain ⟨v, hvk, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK1
    let L1 := Submodule.span ℂ ({v} : Set _)
    obtain ⟨R1, _, hdR1, hsR1⟩ := exists_rel_compl (le_top : L1 ≤ ⊤)
    have hc1 : IsCompl L1 R1 := ⟨hdR1, codisjoint_iff.mpr hsR1⟩
    obtain ⟨U, V, hUV, hUb, hVb⟩ := a1_split M ⊥ ⊤ L1 R1 ⊥ ⊤ isCompl_bot_top hc1 isCompl_bot_top
      (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                      rw [map_smul, show f1 v = 0 from hvk, smul_zero]; exact Submodule.zero_mem _)
      (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _) (fun _ _ => trivial)
      (fun x _ => by rw [show x = 0 from (Submodule.mem_bot ℂ).mp (hV2 ▸ trivial), map_zero]; exact R1.zero_mem)
    obtain ⟨hR0, hR1, _⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
      hv0 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).2.1 ▸ Submodule.mem_span_singleton_self v)))
    exact ⟨1, a1_iso_of_basis M 1 0 v 0 (sp0 hR0)
      (by simpa [hR1] using hc1.sup_eq_top) (sp0 hV2)
      (fun h => (f01_ne h).elim) (fun _ => rfl) (fun _ => hv0) (fun h => (f10_ne h).elim)
      (fun h => (f01_ne h).elim) (fun _ => rfl)
      (by simpa using (show f1 v = 0 from hvk)) (map_zero _)⟩
  · push Not at hK1
    have hf1_inj : Function.Injective f1 := LinearMap.ker_eq_bot.mp hK1
    by_cases hV1 : (⊤ : Submodule ℂ (eigSpace (e1 1) M)) ≠ ⊥
    · obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV1
      have hfv0 : f1 v ≠ 0 := fun h => hv0 (hf1_inj (h.trans (map_zero f1).symm))
      let L1 := Submodule.span ℂ ({v} : Set _)
      obtain ⟨R1, _, hdR1, hsR1⟩ := exists_rel_compl (le_top : L1 ≤ ⊤)
      have hc1 : IsCompl L1 R1 := ⟨hdR1, codisjoint_iff.mpr hsR1⟩
      let L0 := Submodule.span ℂ ({f1 v} : Set _)
      have hd0 : Disjoint L0 (R1.map f1) := by
        refine disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr ?_)
        rintro y ⟨hyL, x, hxR, rfl⟩
        rcases Submodule.mem_span_singleton.mp hyL with ⟨c, hcy⟩
        have hcx : c • v = x := hf1_inj ((map_smul f1 c v).trans hcy)
        have hx0 : x = 0 := hdR1.le_bot ⟨hcx ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, hxR⟩
        simp [hx0]
      obtain ⟨Q0, _, hdQ0, hsQ0⟩ := exists_rel_compl (le_top : L0 ⊔ R1.map f1 ≤ ⊤)
      let R0 := R1.map f1 ⊔ Q0
      have hc0 : IsCompl L0 R0 := by
        refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y ⟨hyL, hyR⟩ => ?_),
          codisjoint_iff.mpr (by rw [show L0 ⊔ R0 = (L0 ⊔ R1.map f1) ⊔ Q0 from (sup_assoc _ _ _).symm, hsQ0])⟩
        obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.mp hyR
        have hq0 : q = 0 := hdQ0.le_bot
          ⟨by have : y - a = q := by rw [← haq]; abel
              rw [← this]; exact sub_mem (Submodule.mem_sup_left hyL) (Submodule.mem_sup_right ha), hq⟩
        exact hd0.le_bot ⟨hyL, by rw [← haq, hq0, add_zero]; exact ha⟩
      obtain ⟨U, V, hUV, hUb, hVb⟩ := a1_split M L0 R0 L1 R1 ⊥ ⊤ hc0 hc1 isCompl_bot_top
        (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                        exact Submodule.mem_span_singleton.mpr ⟨c, (map_smul f1 c v).symm⟩)
        (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _) (fun x hx => Submodule.mem_sup_left ⟨x, hx, rfl⟩)
        (fun x _ => by rw [show x = 0 from (Submodule.mem_bot ℂ).mp (hV2 ▸ trivial), map_zero]; exact R1.zero_mem)
      obtain ⟨hR0, hR1, _⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
        hv0 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).2.1 ▸ Submodule.mem_span_singleton_self v)))
      exact ⟨3, a1_iso_of_basis M 3 (f1 v) v 0
        (by simpa [hR0] using hc0.sup_eq_top) (by simpa [hR1] using hc1.sup_eq_top)
        (sp0 hV2) (fun _ => hfv0) (fun h => (f10_ne h).elim) (fun _ => hv0) (fun h => (f10_ne h).elim)
        (fun h => (f01_ne h).elim) (fun _ => rfl) rfl (map_zero _)⟩
    · push Not at hV1
      have := hind.1
      obtain ⟨z, hz0⟩ := exists_ne (0 : M)
      let v : eigSpace (e1 0) M := ⟨e1 0 • z, by change e1 0 • _ = _; rw [← mul_smul, e1_idem]⟩
      have hv0 : v ≠ 0 := fun h => hz0 (by
        have hs : e1 0 • z + e1 1 • z + e1 2 • z = z := by
          rw [← add_smul, ← add_smul, e1_sum, one_smul]
        have z1 : e1 1 • z = 0 := congrArg Subtype.val ((Submodule.mem_bot ℂ).mp (show (⟨e1 1 • z, by change e1 1 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 1) M) ∈ (⊥ : Submodule ℂ (eigSpace (e1 1) M)) from hV1 ▸ (Submodule.mem_top : (⟨e1 1 • z, by change e1 1 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 1) M) ∈ ⊤)))
        have z2 : e1 2 • z = 0 := congrArg Subtype.val ((Submodule.mem_bot ℂ).mp (show (⟨e1 2 • z, by change e1 2 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 2) M) ∈ (⊥ : Submodule ℂ (eigSpace (e1 2) M)) from hV2 ▸ (Submodule.mem_top : (⟨e1 2 • z, by change e1 2 • _ = _; rw [← mul_smul, e1_idem]⟩ : eigSpace (e1 2) M) ∈ ⊤)))
        rw [← hs, show e1 0 • z = 0 from congrArg Subtype.val h, z1, z2, add_zero, add_zero])
      let L0 := Submodule.span ℂ ({v} : Set _)
      obtain ⟨R0, _, hdR0, hsR0⟩ := exists_rel_compl (le_top : L0 ≤ ⊤)
      have hc0 : IsCompl L0 R0 := ⟨hdR0, codisjoint_iff.mpr hsR0⟩
      obtain ⟨U, V, hUV, hUb, hVb⟩ := a1_split M L0 R0 ⊥ ⊤ ⊥ ⊤ hc0 isCompl_bot_top isCompl_bot_top
        (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _) (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _)
        (fun x _ => by rw [show x = 0 from (Submodule.mem_bot ℂ).mp (hV1 ▸ trivial), map_zero]; exact R0.zero_mem)
        (fun x _ => by rw [show x = 0 from (Submodule.mem_bot ℂ).mp (hV2 ▸ trivial), map_zero]; trivial)
      obtain ⟨hR0, _, _⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
        hv0 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).1 ▸ Submodule.mem_span_singleton_self v)))
      exact ⟨0, a1_iso_of_basis M 0 v 0 0 (by simpa [hR0] using hc0.sup_eq_top)
        (sp0 hV1) (sp0 hV2) (fun _ => hv0) (fun h => (f10_ne h).elim)
        (fun h => (f01_ne h).elim) (fun _ => rfl) (fun h => (f01_ne h).elim) (fun _ => rfl)
        (map_zero _) (map_zero _)⟩

lemma a1_classify_indec_short (M : ModuleCat.{0} A1) (hind : IsIndecomposableMod M)
    (hf2_inj : Function.Injective (f2Map M))
    (hf12 : ∀ x, f1Map M (f2Map M x) = 0) :
    ∃ k : Fin 6, Nonempty (M ≅ U1 k) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A1 M
  let f1 := f1Map M
  let f2 := f2Map M
  have sp0 : ∀ {V : Type} [AddCommGroup V] [Module ℂ V],
      (⊤ : Submodule ℂ V) = ⊥ → Submodule.span ℂ ({(0 : V)} : Set V) = ⊤ :=
    fun h => top_unique (h ▸ bot_le)
  let K12 : Submodule ℂ (eigSpace (e1 2) M) := ⊤
  have hK12_le : ∀ {x}, x ∈ K12 → f1 (f2 x) = 0 := fun _ => hf12 _
  have hK12_top : K12 = ⊤ := rfl
  by_cases hV2 : (⊤ : Submodule ℂ (eigSpace (e1 2) M)) ≠ ⊥
  · obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV2
    have hf2v0 : f2 v ≠ 0 := fun h => hv0 (hf2_inj (h.trans (map_zero f2).symm))
    have hfv0 : f1 (f2 v) = 0 := hK12_le (hK12_top.symm ▸ trivial)
    let L2 := Submodule.span ℂ ({v} : Set _)
    obtain ⟨R2, _, hdR2, hsR2⟩ := exists_rel_compl (le_top : L2 ≤ ⊤)
    have hc2 : IsCompl L2 R2 := ⟨hdR2, codisjoint_iff.mpr hsR2⟩
    let L1 := Submodule.span ℂ ({f2 v} : Set _)
    have hL1k : L1 ≤ LinearMap.ker f1 := (Submodule.span_singleton_le_iff_mem _ _).mpr hfv0
    have hR2k : R2.map f2 ≤ LinearMap.ker f1 := by
      rintro _ ⟨x, _, rfl⟩; exact hK12_le (hK12_top.symm ▸ trivial)
    have hd1 : Disjoint L1 (R2.map f2) := by
      refine disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr ?_)
      rintro y ⟨hyL, x, hxR, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyL with ⟨c, hcy⟩
      have hcx : c • v = x := hf2_inj ((map_smul f2 c v).trans hcy)
      have hx0 : x = 0 := hdR2.le_bot ⟨hcx ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, hxR⟩
      simp [hx0]
    obtain ⟨Q1, hQ1_le, hdQ1, hsQ1⟩ := exists_rel_compl (sup_le hL1k hR2k)
    obtain ⟨P1, _, hdP1, hsP1⟩ := exists_rel_compl (le_top : LinearMap.ker f1 ≤ ⊤)
    let R1 := (R2.map f2 ⊔ Q1) ⊔ P1
    have hc1 : IsCompl L1 R1 := by
      refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y ⟨hyL, hyR⟩ => ?_),
        codisjoint_iff.mpr (by rw [show L1 ⊔ R1 = ((L1 ⊔ R2.map f2) ⊔ Q1) ⊔ P1 by dsimp [R1]; simp only [sup_assoc], hsQ1, hsP1])⟩
      obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.mp hyR
      have hp0 : p = 0 := hdP1.le_bot
        ⟨by have : y - a = p := by rw [← hap]; abel
            rw [← this]; exact sub_mem (hL1k hyL) ((sup_le hR2k hQ1_le) ha), hp⟩
      obtain ⟨b, hb, q, hq, hbq⟩ := Submodule.mem_sup.mp
        (show y ∈ R2.map f2 ⊔ Q1 by rw [← hap, hp0, add_zero]; exact ha)
      have hq0 : q = 0 := hdQ1.le_bot
        ⟨by have : y - b = q := by rw [← hbq]; abel
            rw [← this]; exact sub_mem (Submodule.mem_sup_left hyL) (Submodule.mem_sup_right hb), hq⟩
      exact hd1.le_bot ⟨hyL, by rw [← hbq, hq0, add_zero]; exact hb⟩
    obtain ⟨U, V, hUV, hUb, hVb⟩ := a1_split M ⊥ ⊤ L1 R1 L2 R2 isCompl_bot_top hc1 hc2
      (fun _ hx => hL1k hx)
      (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                      exact Submodule.mem_span_singleton.mpr ⟨c, (map_smul f2 c v).symm⟩)
      (fun _ _ => trivial) (fun x hx => Submodule.mem_sup_left (Submodule.mem_sup_left ⟨x, hx, rfl⟩))
    obtain ⟨hR0, hR1, hR2⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
      hv0 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).2.2 ▸ Submodule.mem_span_singleton_self v)))
    exact ⟨4, a1_iso_of_basis M 4 0 (f2 v) v (sp0 hR0)
      (by simpa [hR1] using hc1.sup_eq_top) (by simpa [hR2] using hc2.sup_eq_top)
      (fun h => (f01_ne h).elim) (fun _ => rfl) (fun _ => hf2v0) (fun h => (f10_ne h).elim)
      (fun _ => hv0) (fun h => (f10_ne h).elim) (by simpa using hfv0) rfl⟩
  · push Not at hV2
    exact a1_classify_indec_noV2 M hind hV2

lemma a1_classify_indec_inj (M : ModuleCat.{0} A1) (hind : IsIndecomposableMod M)
    (hK2 : LinearMap.ker (f2Map M) = ⊥) :
    ∃ k : Fin 6, Nonempty (M ≅ U1 k) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A1 M
  let f1 := f1Map M
  let f2 := f2Map M
  have sp0 : ∀ {V : Type} [AddCommGroup V] [Module ℂ V],
      (⊤ : Submodule ℂ V) = ⊥ → Submodule.span ℂ ({(0 : V)} : Set V) = ⊤ :=
    fun h => top_unique (h ▸ bot_le)
  let K2 := LinearMap.ker f2
  let K12tot := LinearMap.ker (f1.comp f2)
  have hK2_le : K2 ≤ K12tot := fun _ hx => by
    change f1 (f2 _) = 0; rw [show f2 _ = 0 from hx, map_zero]
  obtain ⟨K12, hK12_le, hdK2, hsK2⟩ := exists_rel_compl hK2_le
  obtain ⟨C2, _, hdC2, hsC2⟩ := exists_rel_compl (le_top : K12tot ≤ ⊤)
  have hf2_inj : Function.Injective f2 := LinearMap.ker_eq_bot.mp hK2
  have hK12_eq : K12 = K12tot := by rw [show K2 = ⊥ from hK2, bot_sup_eq] at hsK2; exact hsK2
  have hc2K : IsCompl K12 C2 := ⟨hK12_eq.symm ▸ hdC2, codisjoint_iff.mpr (by rw [hK12_eq, hsC2])⟩
  by_cases hC2 : C2 ≠ ⊥
  · obtain ⟨v, hvC, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC2
    have hfv0 : f1 (f2 v) ≠ 0 := fun h => hv0 (hdC2.le_bot ⟨h, hvC⟩)
    have hf2v0 : f2 v ≠ 0 := fun h => hfv0 (by rw [h, map_zero])
    let L2 := Submodule.span ℂ ({v} : Set _)
    obtain ⟨R2', hR2'_le, hdR2', hsR2'⟩ :=
      exists_rel_compl ((Submodule.span_singleton_le_iff_mem _ _).mpr hvC)
    let R2 := K12 ⊔ R2'
    let L1 := Submodule.span ℂ ({f2 v} : Set _)
    let L0 := Submodule.span ℂ ({f1 (f2 v)} : Set _)
    have hdL0 : Disjoint L0 ((R2.map f2).map f1) := by
      refine disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr ?_)
      rintro z ⟨hzL, _, ⟨x, hxR, rfl⟩, rfl⟩
      rcases Submodule.mem_span_singleton.mp hzL with ⟨c, hcz⟩
      obtain ⟨k, hk, r, hr, hkr⟩ := Submodule.mem_sup.mp hxR
      have hfk : f1 (f2 k) = 0 := hK12_le hk
      have hcr : c • v - r ∈ K12tot := by
        show f1 (f2 (c • v - r)) = 0
        rw [map_sub, map_smul, map_sub, map_smul, hcz, ← hkr, map_add, map_add, hfk, zero_add, sub_self]
      have h0 : c • v = r := sub_eq_zero.mp (hdC2.le_bot ⟨hcr, sub_mem (C2.smul_mem c hvC) (hR2'_le hr)⟩)
      have hcv0 : c • v = 0 := hdR2'.le_bot ⟨Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, h0 ▸ hr⟩
      rw [← hcz, ← map_smul, ← map_smul, hcv0, map_zero, map_zero]
    obtain ⟨Q0, _, hdQ0, hsQ0⟩ := exists_rel_compl (le_top : L0 ⊔ (R2.map f2).map f1 ≤ ⊤)
    let R0 := (R2.map f2).map f1 ⊔ Q0
    have hc0 : IsCompl L0 R0 := by
      refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun z ⟨hzL, hzR⟩ => ?_),
        codisjoint_iff.mpr (by rw [show L0 ⊔ R0 = (L0 ⊔ (R2.map f2).map f1) ⊔ Q0 from (sup_assoc _ _ _).symm, hsQ0])⟩
      obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.mp hzR
      have hq0 : q = 0 := hdQ0.le_bot
        ⟨by have : z - a = q := by rw [← haq]; abel
            rw [← this]; exact sub_mem (Submodule.mem_sup_left hzL) (Submodule.mem_sup_right ha), hq⟩
      exact hdL0.le_bot ⟨hzL, by rw [← haq, hq0, add_zero]; exact ha⟩
    let R1 := R0.comap f1
    have hc1 : IsCompl L1 R1 := by
      refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y ⟨hyL, hyR⟩ => ?_),
        codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun y => ?_)⟩
      · rcases Submodule.mem_span_singleton.mp hyL with ⟨c, rfl⟩
        have : c • f1 (f2 v) = 0 := hc0.disjoint.le_bot
          ⟨Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, by change f1 (c • f2 v) ∈ R0 at hyR; rwa [map_smul] at hyR⟩
        exact (smul_eq_zero.mp this).resolve_right hfv0 ▸ zero_smul ℂ (f2 v)
      · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hc0.sup_eq_top.symm ▸ (trivial : f1 y ∈ ⊤))
        rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
        rw [← add_sub_cancel (c • f2 v) y]
        refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ?_
        show f1 (y - c • f2 v) ∈ R0
        rw [map_sub, map_smul, show f1 y - c • f1 (f2 v) = b by rw [← hab]; abel]; exact hb
    have hc2 : IsCompl L2 R2 := by
      refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxL, hxR⟩ => ?_),
        codisjoint_iff.mpr (by rw [show L2 ⊔ R2 = K12 ⊔ (L2 ⊔ R2') from sup_left_comm _ _ _, hsR2', hc2K.sup_eq_top])⟩
      obtain ⟨k, hk, r, hr, hkr⟩ := Submodule.mem_sup.mp hxR
      have hk0 : k = 0 := hc2K.disjoint.le_bot
        ⟨hk, by have : x - r = k := by rw [← hkr]; abel
                rw [← this]; exact sub_mem (((Submodule.span_singleton_le_iff_mem _ _).mpr hvC) hxL) (hR2'_le hr)⟩
      exact hdR2'.le_bot ⟨hxL, by rw [← hkr, hk0, zero_add]; exact hr⟩
    obtain ⟨U, V, hUV, hUb, hVb⟩ := a1_split M L0 R0 L1 R1 L2 R2 hc0 hc1 hc2
      (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                      exact Submodule.mem_span_singleton.mpr ⟨c, (map_smul f1 c (f2 v)).symm⟩)
      (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                      exact Submodule.mem_span_singleton.mpr ⟨c, (map_smul f2 c v).symm⟩)
      (fun _ hx => hx) (fun x hx => Submodule.mem_sup_left ⟨f2 x, ⟨x, hx, rfl⟩, rfl⟩)
    obtain ⟨hR0, hR1, hR2⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
      hv0 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).2.2 ▸ Submodule.mem_span_singleton_self v)))
    exact ⟨5, a1_iso_of_basis M 5 (f1 (f2 v)) (f2 v) v
      (by simpa [hR0] using hc0.sup_eq_top) (by simpa [hR1] using hc1.sup_eq_top)
      (by simpa [hR2] using hc2.sup_eq_top)
      (fun _ => hfv0) (fun h => (f10_ne h).elim) (fun _ => hf2v0) (fun h => (f10_ne h).elim)
      (fun _ => hv0) (fun h => (f10_ne h).elim) rfl rfl⟩
  · push Not at hC2
    have hK12_top : K12 = ⊤ := by simpa [hC2] using hc2K.sup_eq_top
    exact a1_classify_indec_short M hind hf2_inj fun x => hK12_le (hK12_top ▸ Submodule.mem_top)

lemma a1_classify_indec (M : ModuleCat.{0} A1) (hind : IsIndecomposableMod M) :
    ∃ k : Fin 6, Nonempty (M ≅ U1 k) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A1 M
  let f1 := f1Map M; let f2 := f2Map M
  have sp0 : ∀ {V : Type} [AddCommGroup V] [Module ℂ V],
      (⊤ : Submodule ℂ V) = ⊥ → Submodule.span ℂ ({(0 : V)} : Set V) = ⊤ := fun h => by simp [h]
  let K2 := LinearMap.ker f2
  let K12tot := LinearMap.ker (f1.comp f2)
  have hK2_le : K2 ≤ K12tot := fun x hx => by
    show f1 (f2 x) = 0; rw [show f2 x = 0 from hx, map_zero]
  obtain ⟨K12, hK12_le, hdK2, hsK2⟩ := exists_rel_compl hK2_le
  obtain ⟨C2, _, hdC2, hsC2⟩ := exists_rel_compl (le_top : K12tot ≤ ⊤)
  by_cases hK2 : K2 ≠ ⊥
  · obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK2
    let L2 := Submodule.span ℂ ({v} : Set _)
    obtain ⟨R2, hR2_le, hdR2, hsR2⟩ := exists_rel_compl ((Submodule.span_singleton_le_iff_mem _ _).mpr hvK)
    have hc2 : IsCompl L2 (R2 ⊔ (K12 ⊔ C2)) := by
      refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxL, hxR⟩ => ?_),
        codisjoint_iff.mpr (by rw [← sup_assoc, hsR2, ← sup_assoc, hsK2, hsC2])⟩
      obtain ⟨r, hr, y, hy, hry⟩ := Submodule.mem_sup.mp hxR
      obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hy
      have hxK : x ∈ K2 := ((Submodule.span_singleton_le_iff_mem _ _).mpr hvK) hxL
      have hc0 : c = 0 := hdC2.le_bot
        ⟨by have : x - r - a = c := by rw [← hry, ← hac]; abel
            rw [← this]; exact sub_mem (sub_mem (hK2_le hxK) (hK2_le (hR2_le hr))) (hK12_le ha), hc⟩
      have ha0 : a = 0 := hdK2.le_bot
        ⟨by have : x - r = a := by rw [← hry, ← hac, hc0]; abel
            rw [← this]; exact sub_mem hxK (hR2_le hr), ha⟩
      exact hdR2.le_bot ⟨hxL, by rw [← hry, ← hac, ha0, hc0, add_zero, add_zero]; exact hr⟩
    obtain ⟨U, V, hUV, hUb, hVb⟩ := a1_split M ⊥ ⊤ ⊥ ⊤ L2 (R2 ⊔ (K12 ⊔ C2))
      isCompl_bot_top isCompl_bot_top hc2
      (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _)
      (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                      rw [map_smul, show f2 v = 0 from hvK, smul_zero]; exact Submodule.zero_mem _)
      (fun _ _ => trivial) (fun _ _ => trivial)
    obtain ⟨h0, h1, h2⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
      hv0 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).2.2 ▸ Submodule.mem_span_singleton_self v)))
    exact ⟨2, a1_iso_of_basis M 2 0 0 v (sp0 h0) (sp0 h1) (by simpa [h2] using hc2.sup_eq_top)
      (fun h => (f01_ne h).elim) (fun _ => rfl) (fun h => (f01_ne h).elim) (fun _ => rfl)
      (fun _ => hv0) (fun h => (f10_ne h).elim) (map_zero _)
      (by simpa using (show f2 v = 0 from hvK))⟩
  · push Not at hK2
    exact a1_classify_indec_inj M hind hK2

lemma a1_repFinite : IsRepresentationFinite A1 :=
  ⟨6, U1, fun M _ hind => a1_classify_indec M hind⟩

lemma a1_hereditary : IsHereditaryRing A1 := by
  intro I
  have : Module.Finite A1 I := by
    have : FiniteDimensional ℂ (I.restrictScalars ℂ) := inferInstance
    exact Module.Finite.of_restrictScalars_finite ℂ A1 I
  obtain ⟨k, W, hW, ⟨eW⟩⟩ := exists_indec_decomp (ModuleCat.of A1 I)
  have hproj : ∀ i : Fin k, Module.Projective A1 (W i) := fun i => by
    obtain ⟨c, ⟨ec⟩⟩ := a1_classify_indec (W i) (hW i)
    let g : U1 c →ₗ[A1] A1 := (I.subtype.comp
      (eW.inv.hom.comp (LinearMap.single A1 (fun j => (W j : Type)) i))).comp ec.inv.hom
    have hg : Function.Injective g :=
      Subtype.val_injective.comp (eW.toLinearEquiv.symm.injective.comp
        ((Pi.single_injective (M := fun j => (W j : Type)) i).comp ec.toLinearEquiv.symm.injective))
    have kill1 : ∀ x : A1, e1 1 * x = x → α1_01 * x = 0 → x = 0 := fun x h1 h0 => by
      apply Subtype.ext; ext r s
      have a : ((e1 1).1 * x.1) r s = x.1 r s := congrArg (fun y : A1 => y.1 r s) h1
      have b : (α1_01.1 * x.1) 0 s = 0 := congrArg (fun y : A1 => y.1 0 s) h0
      simp only [e1, α1_01, mkA1, Matrix.mul_apply, Fin.sum_univ_three] at a b
      fin_cases r <;> (simp at a b ⊢; first | exact a.symm | exact b)
    match c, ec, g, hg with
    | 0, ec, g, hg =>
      have : Module.Projective A1 (U1 0) := proj_U1_0
      exact Module.Projective.of_equiv ec.toLinearEquiv.symm
    | 1, ec, g, hg =>
      exfalso
      let u : U1 1 := ⟨⟨⟩, 1, ⟨⟩⟩
      have hu1 : e1 1 • u = u := Triple.ext rfl
        (show (1 : ℂ) * 1 + (0 : ℂ) * 0 = 1 by ring) rfl
      have hu0 : α1_01 • u = 0 := Triple.ext rfl
        (show (0 : ℂ) * 1 + (0 : ℂ) * 0 = 0 by ring) rfl
      have h0 : g u = 0 := kill1 (g u)
        ((map_smul g (e1 1) u).symm.trans (congrArg g hu1))
        ((map_smul g α1_01 u).symm.trans ((congrArg g hu0).trans (map_zero g)))
      exact one_ne_zero (congrArg Triple.v1 (hg (h0.trans (map_zero g).symm)))
    | 2, ec, g, hg =>
      exfalso
      let u : U1 2 := ⟨⟨⟩, ⟨⟩, 1⟩
      have h2 : e1 2 * g u = g u := (map_smul g (e1 2) u).symm.trans
        (congrArg g (Triple.ext rfl rfl (one_mul 1)))
      have hu12 : α1_12 • u = 0 := Triple.ext rfl rfl (zero_mul 1)
      have h12 : α1_12 * g u = 0 :=
        (map_smul g α1_12 u).symm.trans ((congrArg g hu12).trans (map_zero g))
      have h0 : g u = 0 := by
        apply Subtype.ext; ext r s
        have a : ((e1 2).1 * (g u).1) r s = (g u).1 r s := congrArg (fun y : A1 => y.1 r s) h2
        have b : (α1_12.1 * (g u).1) 1 s = 0 := congrArg (fun y : A1 => y.1 1 s) h12
        simp only [e1, α1_12, mkA1, Matrix.mul_apply, Fin.sum_univ_three] at a b
        fin_cases r <;> (simp at a b ⊢; first | exact a.symm | exact b)
      exact one_ne_zero (congrArg Triple.v2 (hg (h0.trans (map_zero g).symm)))
    | 3, ec, g, hg =>
      have : Module.Projective A1 (U1 3) := proj_U1_3
      exact Module.Projective.of_equiv ec.toLinearEquiv.symm
    | 4, ec, g, hg =>
      exfalso
      let u : U1 4 := ⟨⟨⟩, 1, 0⟩
      have h0 : g u = 0 := kill1 (g u)
        ((map_smul g (e1 1) u).symm.trans (congrArg g (Triple.ext rfl
          (show (1 : ℂ) * 1 + (0 : ℂ) * 0 = 1 by ring) (zero_mul 0))))
        ((map_smul g α1_01 u).symm.trans ((congrArg g (show α1_01 • u = 0 from Triple.ext rfl
          (show (0 : ℂ) * 1 + (0 : ℂ) * 0 = 0 by ring) (zero_mul 0))).trans (map_zero g)))
      exact one_ne_zero (congrArg Triple.v1 (hg (h0.trans (map_zero g).symm)))
    | 5, ec, g, hg =>
      have : Module.Projective A1 (U1 5) := proj_U1_5
      exact Module.Projective.of_equiv ec.toLinearEquiv.symm
  have := proj_fin_pi (fun i => (W i : Type)) hproj
  exact Module.Projective.of_equiv eW.toLinearEquiv.symm

def S1 : Fin 3 → ModuleCat.{0} A1
  | 0 => U1 0
  | 1 => U1 1
  | 2 => U1 2

lemma finrank_S1 (i : Fin 3) :
    @Module.finrank ℂ (S1 i) _ _ (Module.restrictScalars ℂ A1 (S1 i)) = 1 := by
  have alg : ∀ c : ℂ, (algebraMap ℂ A1 c).1 = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]; rfl
  match i with
  | 0 =>
    let _ : Module ℂ (S1 0) := Module.restrictScalars ℂ A1 (S1 0)
    exact (LinearEquiv.finrank_eq (show (S1 0 : Type) ≃ₗ[ℂ] ℂ from
      { toFun := fun (v : S1 0) => v.v0, invFun := fun c => ⟨c, ⟨⟩, ⟨⟩⟩,
        left_inv := fun ⟨_, ⟨⟩, ⟨⟩⟩ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun c v => by
          change (algebraMap ℂ A1 c).1 0 0 * v.v0 + (algebraMap ℂ A1 c).1 0 1 * 0 +
            (algebraMap ℂ A1 c).1 0 2 * 0 = c * v.v0
          simp [alg c] })).trans (Module.finrank_self ℂ)
  | 1 =>
    let _ : Module ℂ (S1 1) := Module.restrictScalars ℂ A1 (S1 1)
    exact (LinearEquiv.finrank_eq (show (S1 1 : Type) ≃ₗ[ℂ] ℂ from
      { toFun := fun (v : S1 1) => v.v1, invFun := fun c => ⟨⟨⟩, c, ⟨⟩⟩,
        left_inv := fun ⟨⟨⟩, _, ⟨⟩⟩ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun c v => by
          change (algebraMap ℂ A1 c).1 1 1 * v.v1 + (algebraMap ℂ A1 c).1 1 2 * 0 = c * v.v1
          simp [alg c] })).trans (Module.finrank_self ℂ)
  | 2 =>
    let _ : Module ℂ (S1 2) := Module.restrictScalars ℂ A1 (S1 2)
    exact (LinearEquiv.finrank_eq (show (S1 2 : Type) ≃ₗ[ℂ] ℂ from
      { toFun := fun (v : S1 2) => v.v2, invFun := fun c => ⟨⟨⟩, ⟨⟩, c⟩,
        left_inv := fun ⟨⟨⟩, ⟨⟩, _⟩ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun c v => by
          change (algebraMap ℂ A1 c).1 2 2 * v.v2 = c * v.v2
          simp [alg c] })).trans (Module.finrank_self ℂ)

lemma a1_simples : IsCompleteSimpleFamily A1 3 S1 := by
  refine ⟨fun i => isSimple_of_finrank_one (S1 i) (finrank_S1 i), fun i j ⟨eij⟩ => ?_, fun L hL => ?_⟩
  · by_contra hij
    match i, j, hij, eij with
    | 0, 0, hij, _ | 1, 1, hij, _ | 2, 2, hij, _ => exact hij rfl
    | 0, 1, _, eij | 0, 2, _, eij | 1, 0, _, eij | 1, 2, _, eij | 2, 0, _, eij | 2, 1, _, eij =>
      have h0 := (eigRank_U1 _ 0).symm.trans ((eig_iso_finrank (e1 0) eij).trans (eigRank_U1 _ 0))
      have h1 := (eigRank_U1 _ 1).symm.trans ((eig_iso_finrank (e1 1) eij).trans (eigRank_U1 _ 1))
      dsimp [dimU1] at h0 h1; omega
  · obtain ⟨k, ⟨ek⟩⟩ := a1_classify_indec L (isIndec_of_isSimple L hL)
    have := hL; have hUk : IsSimpleModule A1 (U1 k) := IsSimpleModule.congr ek.toLinearEquiv.symm
    match k, ek, hUk with
    | 0, ek, hUk =>
      exact ⟨0, ⟨ek⟩⟩
    | 1, ek, hUk =>
      exact ⟨1, ⟨ek⟩⟩
    | 2, ek, hUk =>
      exact ⟨2, ⟨ek⟩⟩
    | 3, ek, hUk =>
      exfalso; refine not_isSimple_of_proper_submod (LinearMap.range (resU1 1).f.hom) ?_ ?_ hUk
      · intro h; exact one_ne_zero (congrArg Triple.v0
          ((Submodule.eq_bot_iff _).mp h _ ⟨(⟨1, ⟨⟩, ⟨⟩⟩ : U1 0), rfl⟩))
      · intro h; obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp h ⟨0, 1, ⟨⟩⟩
        exact zero_ne_one (congrArg Triple.v1 hu)
    | 4, ek, hUk =>
      exfalso
      let sub4 : Submodule A1 (U1 4) :=
        { carrier := {v | v.v2 = 0}, zero_mem' := rfl,
          add_mem' := fun ha hb => by change _ + _ = 0; rw [ha, hb, add_zero],
          smul_mem' := fun m v hv => by change m.1 2 2 * v.v2 = 0; rw [hv, mul_zero] }
      refine not_isSimple_of_proper_submod sub4 ?_ ?_ hUk
      · intro h; exact one_ne_zero (congrArg Triple.v1
          ((Submodule.eq_bot_iff sub4).mp h (⟨⟨⟩, 1, 0⟩ : U1 4) rfl))
      · intro h; exact one_ne_zero (Submodule.eq_top_iff'.mp h (⟨⟨⟩, 0, 1⟩ : U1 4))
    | 5, ek, hUk =>
      exfalso; refine not_isSimple_of_proper_submod (LinearMap.range (resU1 4).f.hom) ?_ ?_ hUk
      · intro h; exact one_ne_zero (congrArg Triple.v0
          ((Submodule.eq_bot_iff _).mp h _ ⟨(⟨1, ⟨⟩, ⟨⟩⟩ : U1 0), rfl⟩))
      · intro h; obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp h ⟨0, 0, 1⟩
        exact zero_ne_one (congrArg Triple.v2 hu)

lemma finrank_ext1_S1 (i j : Fin 3) :
    Module.finrank ℂ (Ext (S1 i) (S1 j) 1) =
      if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
  have : ∀ k, Module.Finite A1 (U1 k) := finite_U1
  have hhom : Module.finrank ℂ (S1 i ⟶ S1 j) = if i = j then 1 else 0 := by
    rw [finrank_hom_simple (S1 i) (S1 j) (finrank_S1 i) (finrank_S1 j) (a1_simples.1 i) (a1_simples.1 j)]
    have : Nonempty (S1 i ≅ S1 j) ↔ i = j := ⟨a1_simples.2.1 i j, fun h => h ▸ ⟨Iso.refl _⟩⟩
    simp [this]
  have heu : eulerForm ℂ (S1 i) (S1 j) =
      (Module.finrank ℂ (Ext (S1 i) (S1 j) 1) : ℤ) - (Module.finrank ℂ (S1 i ⟶ S1 j) : ℤ) := rfl
  match i, j, hhom, heu with
  | 0, 0, hhom, heu | 0, 1, hhom, heu | 0, 2, hhom, heu
  | 1, 0, hhom, heu | 1, 1, hhom, heu | 1, 2, hhom, heu
  | 2, 0, hhom, heu | 2, 1, hhom, heu | 2, 2, hhom, heu =>
    dsimp [S1] at heu hhom ⊢
    rw [eulerForm_U1, eigRank_U1, eigRank_U1, eigRank_U1] at heu
    dsimp [dimU1] at heu
    omega

lemma sum6_binary_le_four (b : Fin 6 → ℤ) (hb : ∀ k : Fin 6, b k = 0 ∨ b k = 1)
    (g : Fin 6 → ℤ)
    (hg0 : g 0 = b 1 + b 4 - b 0) (hg1 : g 1 = b 2 - b 1 - b 3)
    (hg2 : g 2 = -(b 2 + b 4 + b 5)) (hg3 : g 3 = b 2 + b 4 - b 0 - b 3)
    (hg4 : g 4 = -(b 1 + b 3 + b 4 + b 5)) (hg5 : g 5 = -(b 0 + b 3 + b 5)) :
    (∑ l : Fin 6, max 0 (g l)) ≤ 4 := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  have m01 : max 0 (g 0) + max 0 (g 1) ≤ 2 := by rw [hg0, hg1]; omega
  have m2 : max 0 (g 2) ≤ 0 := by rw [hg2]; omega
  have m3 : max 0 (g 3) ≤ 2 := by rw [hg3]; omega
  have m4 : max 0 (g 4) ≤ 0 := by rw [hg4]; omega
  have m5 : max 0 (g 5) ≤ 0 := by rw [hg5]; omega
  rw [Fin.sum_univ_six]; omega

lemma eulerForm_A1_basic_le_four (M N : ModuleCat.{0} A1)
    (hM : IsBasicMod M) (hN : IsBasicMod N) :
    eulerForm ℂ M N ≤ 4 := by
  rcases hM with ⟨s, UM, hUMind, hUMinj, ⟨eM⟩⟩
  rcases hN with ⟨t, UN, hUNind, hUNinj, ⟨eN⟩⟩
  choose fM hfM using fun i : Fin s => a1_classify_indec (UM i) (hUMind i)
  choose fN hfN using fun j : Fin t => a1_classify_indec (UN j) (hUNind j)
  have hfM_inj : Function.Injective fM := fun i₁ i₂ h =>
    hUMinj i₁ i₂ ⟨(hfM i₁).some.trans (h ▸ (hfM i₂).some.symm)⟩
  have hfN_inj : Function.Injective fN := fun j₁ j₂ h =>
    hUNinj j₁ j₂ ⟨(hfN j₁).some.trans (h ▸ (hfN j₂).some.symm)⟩
  let eM' : M ≅ ModuleCat.of A1 (∀ i : Fin s, U1 (fM i)) :=
    eM.trans (LinearEquiv.toModuleIso
      { toFun := fun x i => (hfM i).some.hom.hom (x i)
        invFun := fun y i => (hfM i).some.inv.hom (y i)
        left_inv := fun x => funext fun i =>
          DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hfM i).some.hom_inv_id) (x i)
        right_inv := fun y => funext fun i =>
          DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hfM i).some.inv_hom_id) (y i)
        map_add' := fun x y => funext fun i => map_add _ (x i) (y i)
        map_smul' := fun r x => funext fun i => map_smul _ r (x i) })
  let eN' : N ≅ ModuleCat.of A1 (∀ j : Fin t, U1 (fN j)) :=
    eN.trans (LinearEquiv.toModuleIso
      { toFun := fun x j => (hfN j).some.hom.hom (x j)
        invFun := fun y j => (hfN j).some.inv.hom (y j)
        left_inv := fun x => funext fun j =>
          DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hfN j).some.hom_inv_id) (x j)
        right_inv := fun y => funext fun j =>
          DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hfN j).some.inv_hom_id) (y j)
        map_add' := fun x y => funext fun j => map_add _ (x j) (y j)
        map_smul' := fun r x => funext fun j => map_smul _ r (x j) })
  have : ∀ k, Module.Finite A1 (U1 k) := finite_U1
  let N' : ModuleCat.{0} A1 := ModuleCat.of A1 (∀ j : Fin t, U1 (fN j))
  have : Module.Finite A1 N' := inferInstance
  rw [eulerForm_congr eM' eN',
    eulerForm_pi_left (fun i => resU1 (fM i)) N'
      (fun i => (finDim_resU1 (fM i) N').1) (fun i => (finDim_resU1 (fM i) N').2)]
  have hpair : ∀ k l : Fin 6, eulerForm ℂ (U1 k) (U1 l) =
      (dimU1 k 2 : ℤ) * (dimU1 l 1 : ℤ) + (dimU1 k 1 : ℤ) * (dimU1 l 0 : ℤ) -
      (dimU1 k 0 : ℤ) * (dimU1 l 0 : ℤ) - (dimU1 k 1 : ℤ) * (dimU1 l 1 : ℤ) -
      (dimU1 k 2 : ℤ) * (dimU1 l 2 : ℤ) := fun k l => by
    rw [eulerForm_U1 k (U1 l), eigRank_U1, eigRank_U1, eigRank_U1]
  have hrew : (∑ i : Fin s, eulerForm ℂ (U1 (fM i)) N') =
      ∑ j : Fin t, ∑ i : Fin s, eulerForm ℂ (U1 (fM i)) (U1 (fN j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      eulerForm_pi_right (resU1 (fM i)) (fun j => U1 (fN j))
        (fun j => (finDim_resU1 (fM i) (U1 (fN j))).1)
        (fun j => (finDim_resU1 (fM i) (U1 (fN j))).2)
  rw [hrew]
  let SM : Finset (Fin 6) := Finset.univ.image fM
  let SN : Finset (Fin 6) := Finset.univ.image fN
  have himg : (∑ j : Fin t, ∑ i : Fin s, eulerForm ℂ (U1 (fM i)) (U1 (fN j))) =
      ∑ l ∈ SN, ∑ k ∈ SM, eulerForm ℂ (U1 k) (U1 l) := by
    symm
    rw [Finset.sum_image (f := fun l => ∑ k ∈ SM, eulerForm ℂ (U1 k) (U1 l))
      (fun _ _ _ _ h => hfN_inj h)]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_image (f := fun k => eulerForm ℂ (U1 k) (U1 (fN j)))
        (fun _ _ _ _ h => hfM_inj h)
  rw [himg]
  let b : Fin 6 → ℤ := fun k => if k ∈ SM then 1 else 0
  let g : Fin 6 → ℤ := fun l => ∑ k : Fin 6, b k * eulerForm ℂ (U1 k) (U1 l)
  have hinner : ∀ l : Fin 6, (∑ k ∈ SM, eulerForm ℂ (U1 k) (U1 l)) = g l := fun l => by
    simp [g, b, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hinner]
  refine le_trans ((Finset.sum_le_sum fun l _ => le_max_right 0 (g l)).trans
    (Finset.sum_le_univ_sum_of_nonneg fun l => le_max_left 0 (g l))) ?_
  have hb : ∀ k : Fin 6, b k = 0 ∨ b k = 1 := fun k => by
    simp only [b]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have ev1 : ∀ l : Fin 6, g l =
      b 0 * ((dimU1 0 2 : ℤ) * (dimU1 l 1 : ℤ) + (dimU1 0 1 : ℤ) * (dimU1 l 0 : ℤ) -
        (dimU1 0 0 : ℤ) * (dimU1 l 0 : ℤ) - (dimU1 0 1 : ℤ) * (dimU1 l 1 : ℤ) -
        (dimU1 0 2 : ℤ) * (dimU1 l 2 : ℤ)) +
      b 1 * ((dimU1 1 2 : ℤ) * (dimU1 l 1 : ℤ) + (dimU1 1 1 : ℤ) * (dimU1 l 0 : ℤ) -
        (dimU1 1 0 : ℤ) * (dimU1 l 0 : ℤ) - (dimU1 1 1 : ℤ) * (dimU1 l 1 : ℤ) -
        (dimU1 1 2 : ℤ) * (dimU1 l 2 : ℤ)) +
      b 2 * ((dimU1 2 2 : ℤ) * (dimU1 l 1 : ℤ) + (dimU1 2 1 : ℤ) * (dimU1 l 0 : ℤ) -
        (dimU1 2 0 : ℤ) * (dimU1 l 0 : ℤ) - (dimU1 2 1 : ℤ) * (dimU1 l 1 : ℤ) -
        (dimU1 2 2 : ℤ) * (dimU1 l 2 : ℤ)) +
      b 3 * ((dimU1 3 2 : ℤ) * (dimU1 l 1 : ℤ) + (dimU1 3 1 : ℤ) * (dimU1 l 0 : ℤ) -
        (dimU1 3 0 : ℤ) * (dimU1 l 0 : ℤ) - (dimU1 3 1 : ℤ) * (dimU1 l 1 : ℤ) -
        (dimU1 3 2 : ℤ) * (dimU1 l 2 : ℤ)) +
      b 4 * ((dimU1 4 2 : ℤ) * (dimU1 l 1 : ℤ) + (dimU1 4 1 : ℤ) * (dimU1 l 0 : ℤ) -
        (dimU1 4 0 : ℤ) * (dimU1 l 0 : ℤ) - (dimU1 4 1 : ℤ) * (dimU1 l 1 : ℤ) -
        (dimU1 4 2 : ℤ) * (dimU1 l 2 : ℤ)) +
      b 5 * ((dimU1 5 2 : ℤ) * (dimU1 l 1 : ℤ) + (dimU1 5 1 : ℤ) * (dimU1 l 0 : ℤ) -
        (dimU1 5 0 : ℤ) * (dimU1 l 0 : ℤ) - (dimU1 5 1 : ℤ) * (dimU1 l 1 : ℤ) -
        (dimU1 5 2 : ℤ) * (dimU1 l 2 : ℤ)) := fun l => by
    dsimp only [g]; rw [Fin.sum_univ_six, hpair, hpair, hpair, hpair, hpair, hpair]
  exact sum6_binary_le_four b hb g
    (by rw [ev1 0]; dsimp [dimU1]; ring)
    (by rw [ev1 1]; dsimp [dimU1]; ring)
    (by rw [ev1 2]; dsimp [dimU1]; ring)
    (by rw [ev1 3]; dsimp [dimU1]; ring)
    (by rw [ev1 4]; dsimp [dimU1]; ring)
    (by rw [ev1 5]; dsimp [dimU1]; ring)

/-! ### Part 3: The algebra `A₂ = ℂ(0 → 1 ← 2)` and tilting pair with Euler form `5` -/

def A2Sub : Subalgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {m | m 0 1 = 0 ∧ m 0 2 = 0 ∧ m 2 0 = 0 ∧ m 2 1 = 0}
  mul_mem' := by
    rintro a b ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, b1, b2, b3, b4]
  one_mem' := by simp
  add_mem' := by rintro a b ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩; simp [a1, a2, a3, a4, b1, b2, b3, b4]
  zero_mem' := by simp
  algebraMap_mem' := fun _ => by simp [Algebra.algebraMap_eq_smul_one]

abbrev A2 : Type := A2Sub

instance : FiniteDimensional ℂ A2 := inferInstance

def mkA2 (a00 a10 a11 a12 a22 : ℂ) : A2 :=
  ⟨!![a00, 0, 0; a10, a11, a12; 0, 0, a22], ⟨rfl, rfl, rfl, rfl⟩⟩

def e2 : Fin 3 → A2
  | 0 => mkA2 1 0 0 0 0
  | 1 => mkA2 0 0 1 0 0
  | 2 => mkA2 0 0 0 0 1

def α2_10 : A2 := mkA2 0 1 0 0 0
def α2_12 : A2 := mkA2 0 0 0 1 0

lemma e2_idem (i : Fin 3) : e2 i * e2 i = e2 i := by
  fin_cases i <;> (apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
    simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three])

lemma e2_orth {i j : Fin 3} (h : i ≠ j) : e2 i * e2 j = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    (apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
      simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three])

lemma e2_sum : e2 0 + e2 1 + e2 2 = 1 := by
  apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [e2, mkA2]

abbrev rep2Mod {V0 V1 V2 : Type} [AddCommGroup V0] [Module ℂ V0]
    [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (g0 : V0 →ₗ[ℂ] V1) (g2 : V2 →ₗ[ℂ] V1) : Module A2 (Triple V0 V1 V2) where
  smul m v :=
    ⟨m.1 0 0 • v.v0,
     m.1 1 0 • g0 v.v0 + m.1 1 1 • v.v1 + m.1 1 2 • g2 v.v2,
     m.1 2 2 • v.v2⟩
  one_smul v := Triple.ext (one_smul ℂ v.v0)
    (show (0 : ℂ) • g0 v.v0 + (1 : ℂ) • v.v1 + (0 : ℂ) • g2 v.v2 = v.v1 by simp) (one_smul ℂ v.v2)
  mul_smul a b v := by
    rcases a with ⟨a, a1, a2, a3, a4⟩; rcases b with ⟨b, b1, b2, b3, b4⟩
    have m00 : (a * b) 0 0 = a 0 0 * b 0 0 := by simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2]
    have m10 : (a * b) 1 0 = a 1 0 * b 0 0 + a 1 1 * b 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_three, b3]
    have m11 : (a * b) 1 1 = a 1 1 * b 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_three, b1, b4]
    have m12 : (a * b) 1 2 = a 1 1 * b 1 2 + a 1 2 * b 2 2 := by simp [Matrix.mul_apply, Fin.sum_univ_three, b2]
    have m22 : (a * b) 2 2 = a 2 2 * b 2 2 := by simp [Matrix.mul_apply, Fin.sum_univ_three, a3, a4]
    exact Triple.ext
      (show (a * b) 0 0 • v.v0 = a 0 0 • (b 0 0 • v.v0) by rw [m00, mul_smul])
      (show (a * b) 1 0 • g0 v.v0 + (a * b) 1 1 • v.v1 + (a * b) 1 2 • g2 v.v2 =
          a 1 0 • g0 (b 0 0 • v.v0) + a 1 1 • (b 1 0 • g0 v.v0 + b 1 1 • v.v1 + b 1 2 • g2 v.v2) +
          a 1 2 • g2 (b 2 2 • v.v2) by
        simp only [m10, m11, m12, map_smul, add_smul, smul_add, mul_smul]; abel)
      (show (a * b) 2 2 • v.v2 = a 2 2 • (b 2 2 • v.v2) by rw [m22, mul_smul])
  smul_zero m := Triple.ext (smul_zero _)
    (show m.1 1 0 • g0 0 + m.1 1 1 • (0 : V1) + m.1 1 2 • g2 0 = 0 by simp) (smul_zero _)
  smul_add m x y := Triple.ext (smul_add _ _ _)
    (show m.1 1 0 • g0 (x.v0 + y.v0) + m.1 1 1 • (x.v1 + y.v1) + m.1 1 2 • g2 (x.v2 + y.v2) =
        (m.1 1 0 • g0 x.v0 + m.1 1 1 • x.v1 + m.1 1 2 • g2 x.v2) +
        (m.1 1 0 • g0 y.v0 + m.1 1 1 • y.v1 + m.1 1 2 • g2 y.v2) by
      simp only [map_add, smul_add]; abel) (smul_add _ _ _)
  add_smul a b v := Triple.ext (add_smul _ _ _)
    (show (a.1 1 0 + b.1 1 0) • g0 v.v0 + (a.1 1 1 + b.1 1 1) • v.v1 + (a.1 1 2 + b.1 1 2) • g2 v.v2 =
        (a.1 1 0 • g0 v.v0 + a.1 1 1 • v.v1 + a.1 1 2 • g2 v.v2) +
        (b.1 1 0 • g0 v.v0 + b.1 1 1 • v.v1 + b.1 1 2 • g2 v.v2) by
      simp only [add_smul]; abel) (add_smul _ _ _)
  zero_smul v := Triple.ext (zero_smul ℂ v.v0)
    (show (0 : ℂ) • g0 v.v0 + (0 : ℂ) • v.v1 + (0 : ℂ) • g2 v.v2 = 0 by simp) (zero_smul ℂ v.v2)

def mkRep2 (V0 V1 V2 : Type) [AddCommGroup V0] [Module ℂ V0]
    [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (g0 : V0 →ₗ[ℂ] V1) (g2 : V2 →ₗ[ℂ] V1) : ModuleCat.{0} A2 :=
  @ModuleCat.of A2 _ (Triple V0 V1 V2) _ (rep2Mod g0 g2)

lemma mkRep2_finite {V0 V1 V2 : Type} [AddCommGroup V0] [Module ℂ V0] [FiniteDimensional ℂ V0]
    [AddCommGroup V1] [Module ℂ V1] [FiniteDimensional ℂ V1]
    [AddCommGroup V2] [Module ℂ V2] [FiniteDimensional ℂ V2]
    (g0 : V0 →ₗ[ℂ] V1) (g2 : V2 →ₗ[ℂ] V1) :
    Module.Finite A2 (mkRep2 V0 V1 V2 g0 g2) := by
  let M := mkRep2 V0 V1 V2 g0 g2
  let _ : Module ℂ M := Module.restrictScalars ℂ A2 M
  have : IsScalarTower ℂ A2 M := IsScalarTower.restrictScalars ℂ A2 M
  let eqv : (V0 × V1 × V2) ≃ₗ[ℂ] M :=
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩, invFun := fun x => (x.v0, x.v1, x.v2),
      left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl,
      map_add' := fun _ _ => rfl,
      map_smul' := fun c p => by
        have hc : (algebraMap ℂ A2 c).1 = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          rw [Algebra.algebraMap_eq_smul_one]; rfl
        exact Triple.ext
          (by change c • p.1 = (algebraMap ℂ A2 c).1 0 0 • p.1; simp [hc])
          (by change c • p.2.1 = (algebraMap ℂ A2 c).1 1 0 • g0 p.1 + (algebraMap ℂ A2 c).1 1 1 • p.2.1 +
                (algebraMap ℂ A2 c).1 1 2 • g2 p.2.2; simp [hc])
          (by change c • p.2.2 = (algebraMap ℂ A2 c).1 2 2 • p.2.2; simp [hc]) }
  have : Module.Finite ℂ M := eqv.finiteDimensional
  exact Module.Finite.of_restrictScalars_finite ℂ A2 M

lemma mkRep2_eigRank {V0 V1 V2 : Type} [AddCommGroup V0] [Module ℂ V0]
    [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (g0 : V0 →ₗ[ℂ] V1) (g2 : V2 →ₗ[ℂ] V1) :
    eigRank (e2 0) (mkRep2 V0 V1 V2 g0 g2) = Module.finrank ℂ V0 ∧
    eigRank (e2 1) (mkRep2 V0 V1 V2 g0 g2) = Module.finrank ℂ V1 ∧
    eigRank (e2 2) (mkRep2 V0 V1 V2 g0 g2) = Module.finrank ℂ V2 := by
  let M := mkRep2 V0 V1 V2 g0 g2
  let _ : Module ℂ M := Module.restrictScalars ℂ A2 M
  refine ⟨LinearEquiv.finrank_eq (R := ℂ) (M := eigSpace (e2 0) M) (N := V0)
    { toFun := fun (x : eigSpace (e2 0) M) => x.1.v0
      invFun := fun v => ⟨⟨v, 0, 0⟩, Triple.ext (one_smul ℂ v)
        (by change (0 : ℂ) • _ + (0 : ℂ) • _ + (0 : ℂ) • _ = 0; simp) (zero_smul ℂ 0)⟩
      left_inv := fun ⟨⟨x0, x1, x2⟩, hx⟩ => Subtype.ext (Triple.ext rfl
        (by have h : (0 : ℂ) • g0 x0 + (0 : ℂ) • x1 + (0 : ℂ) • g2 x2 = x1 :=
              congrArg Triple.v1 hx; simpa using h)
        (by have h : (0 : ℂ) • x2 = x2 := congrArg Triple.v2 hx; simpa using h))
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change (algebraMap ℂ A2 c).1 0 0 • x.1.v0 = c • x.1.v0
        simp [Algebra.algebraMap_eq_smul_one] },
    LinearEquiv.finrank_eq (R := ℂ) (M := eigSpace (e2 1) M) (N := V1)
    { toFun := fun (x : eigSpace (e2 1) M) => x.1.v1
      invFun := fun v => ⟨⟨0, v, 0⟩, Triple.ext (zero_smul ℂ 0)
        (by change (0 : ℂ) • _ + (1 : ℂ) • v + (0 : ℂ) • _ = v; simp) (zero_smul ℂ 0)⟩
      left_inv := fun ⟨⟨x0, x1, x2⟩, hx⟩ => Subtype.ext (Triple.ext
        (by have h : (0 : ℂ) • x0 = x0 := congrArg Triple.v0 hx; simpa using h) rfl
        (by have h : (0 : ℂ) • x2 = x2 := congrArg Triple.v2 hx; simpa using h))
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change (algebraMap ℂ A2 c).1 1 0 • _ + (algebraMap ℂ A2 c).1 1 1 • x.1.v1 +
          (algebraMap ℂ A2 c).1 1 2 • _ = c • x.1.v1
        simp [Algebra.algebraMap_eq_smul_one] },
    LinearEquiv.finrank_eq (R := ℂ) (M := eigSpace (e2 2) M) (N := V2)
    { toFun := fun (x : eigSpace (e2 2) M) => x.1.v2
      invFun := fun v => ⟨⟨0, 0, v⟩, Triple.ext (zero_smul ℂ 0)
        (by change (0 : ℂ) • _ + (0 : ℂ) • _ + (0 : ℂ) • _ = 0; simp) (one_smul ℂ v)⟩
      left_inv := fun ⟨⟨x0, x1, x2⟩, hx⟩ => Subtype.ext (Triple.ext
        (by have h : (0 : ℂ) • x0 = x0 := congrArg Triple.v0 hx; simpa using h)
        (by have h : (0 : ℂ) • g0 x0 + (0 : ℂ) • x1 + (0 : ℂ) • g2 x2 = x1 :=
              congrArg Triple.v1 hx; simpa using h) rfl)
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change (algebraMap ℂ A2 c).1 2 2 • x.1.v2 = c • x.1.v2
        simp [Algebra.algebraMap_eq_smul_one] }⟩

def U2 : Fin 6 → ModuleCat.{0} A2
  | 0 => mkRep2 ℂ PUnit PUnit 0 0
  | 1 => mkRep2 PUnit ℂ PUnit 0 0
  | 2 => mkRep2 PUnit PUnit ℂ 0 0
  | 3 => mkRep2 ℂ ℂ PUnit LinearMap.id 0
  | 4 => mkRep2 PUnit ℂ ℂ 0 LinearMap.id
  | 5 => mkRep2 ℂ ℂ ℂ LinearMap.id LinearMap.id

def dimU2 : Fin 6 → Fin 3 → ℕ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 0]
  | 4 => ![0, 1, 1]
  | 5 => ![1, 1, 1]

lemma finite_U2 (k : Fin 6) : Module.Finite A2 (U2 k) := by
  fin_cases k <;> dsimp [U2] <;> exact mkRep2_finite _ _

lemma eigRank_U2 (k : Fin 6) (i : Fin 3) : eigRank (e2 i) (U2 k) = dimU2 k i := by
  have hc : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hp : Module.finrank ℂ PUnit.{1} = 0 := Module.finrank_zero_of_subsingleton
  fin_cases k
  · obtain ⟨h0, h1, h2⟩ := mkRep2_eigRank (0 : ℂ →ₗ[ℂ] PUnit) (0 : PUnit →ₗ[ℂ] PUnit)
    fin_cases i <;> [exact h0.trans hc; exact h1.trans hp; exact h2.trans hp]
  · obtain ⟨h0, h1, h2⟩ := mkRep2_eigRank (0 : PUnit →ₗ[ℂ] ℂ) (0 : PUnit →ₗ[ℂ] ℂ)
    fin_cases i <;> [exact h0.trans hp; exact h1.trans hc; exact h2.trans hp]
  · obtain ⟨h0, h1, h2⟩ := mkRep2_eigRank (0 : PUnit →ₗ[ℂ] PUnit) (0 : ℂ →ₗ[ℂ] PUnit)
    fin_cases i <;> [exact h0.trans hp; exact h1.trans hp; exact h2.trans hc]
  · obtain ⟨h0, h1, h2⟩ := mkRep2_eigRank (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (0 : PUnit →ₗ[ℂ] ℂ)
    fin_cases i <;> [exact h0.trans hc; exact h1.trans hc; exact h2.trans hp]
  · obtain ⟨h0, h1, h2⟩ := mkRep2_eigRank (0 : PUnit →ₗ[ℂ] ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    fin_cases i <;> [exact h0.trans hp; exact h1.trans hc; exact h2.trans hc]
  · obtain ⟨h0, h1, h2⟩ := mkRep2_eigRank (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    fin_cases i <;> [exact h0.trans hc; exact h1.trans hc; exact h2.trans hc]

def isoP2_0 : ModuleCat.of A2 (idemSubmod (e2 0)) ≅ U2 3 :=
  LinearEquiv.toModuleIso ({
      toFun := fun x => ⟨x.1.1 0 0, x.1.1 1 0, ⟨⟩⟩
      invFun := fun v => ⟨mkA2 v.v0 v.v1 0 0 0, mkA2 v.v0 v.v1 0 0 0, by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three]⟩
      left_inv := fun ⟨_, a, rfl⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext r s
        fin_cases r <;> fin_cases s <;>
          simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three, a.2.2.2.1]
      right_inv := fun ⟨_, _, ⟨⟩⟩ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun m x => Triple.ext
        (by change (m.1 * x.1.1) 0 0 = m.1 0 0 * x.1.1 0 0
            simp [Matrix.mul_apply, Fin.sum_univ_three, m.2.1, m.2.2.1])
        (by change (m.1 * x.1.1) 1 0 = m.1 1 0 * x.1.1 0 0 + m.1 1 1 * x.1.1 1 0 + m.1 1 2 * 0
            simp [Matrix.mul_apply, Fin.sum_univ_three, x.1.2.2.2.1]) rfl } : (idemSubmod (e2 0) : Type) ≃ₗ[A2] (U2 3 : Type))

def isoP2_1 : ModuleCat.of A2 (idemSubmod (e2 1)) ≅ U2 1 :=
  LinearEquiv.toModuleIso ({
      toFun := fun x => ⟨⟨⟩, x.1.1 1 1, ⟨⟩⟩
      invFun := fun v => ⟨mkA2 0 0 v.v1 0 0, mkA2 0 0 v.v1 0 0, by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three]⟩
      left_inv := fun ⟨_, a, rfl⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext r s
        fin_cases r <;> fin_cases s <;>
          simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three, a.2.1, a.2.2.2.2]
      right_inv := fun ⟨⟨⟩, _, ⟨⟩⟩ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun m x => Triple.ext rfl
        (by change (m.1 * x.1.1) 1 1 = m.1 1 0 * 0 + m.1 1 1 * x.1.1 1 1 + m.1 1 2 * 0
            simp [Matrix.mul_apply, Fin.sum_univ_three, x.1.2.1, x.1.2.2.2]) rfl } : (idemSubmod (e2 1) : Type) ≃ₗ[A2] (U2 1 : Type))

def isoP2_2 : ModuleCat.of A2 (idemSubmod (e2 2)) ≅ U2 4 :=
  LinearEquiv.toModuleIso ({
      toFun := fun x => ⟨⟨⟩, x.1.1 1 2, x.1.1 2 2⟩
      invFun := fun v => ⟨mkA2 0 0 0 v.v1 v.v2, mkA2 0 0 0 v.v1 v.v2, by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three]⟩
      left_inv := fun ⟨_, a, rfl⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext r s
        fin_cases r <;> fin_cases s <;>
          simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three, a.2.2.1]
      right_inv := fun ⟨⟨⟩, _, _⟩ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun m x => Triple.ext rfl
        (by change (m.1 * x.1.1) 1 2 = m.1 1 0 * 0 + m.1 1 1 * x.1.1 1 2 + m.1 1 2 * x.1.1 2 2
            simp [Matrix.mul_apply, Fin.sum_univ_three, x.1.2.2.1])
        (by change (m.1 * x.1.1) 2 2 = m.1 2 2 * x.1.1 2 2
            simp [Matrix.mul_apply, Fin.sum_univ_three, m.2.2.2.1, m.2.2.2.2]) } : (idemSubmod (e2 2) : Type) ≃ₗ[A2] (U2 4 : Type))

lemma proj_U2_3 : Module.Projective A2 (U2 3) := by
  have := idem_projective (e2 0) (e2_idem 0); exact Module.Projective.of_equiv isoP2_0.toLinearEquiv
lemma proj_U2_1 : Module.Projective A2 (U2 1) := by
  have := idem_projective (e2 1) (e2_idem 1); exact Module.Projective.of_equiv isoP2_1.toLinearEquiv
lemma proj_U2_4 : Module.Projective A2 (U2 4) := by
  have := idem_projective (e2 2) (e2_idem 2); exact Module.Projective.of_equiv isoP2_2.toLinearEquiv

lemma e2_1_mul_α2_10 : e2 1 * α2_10 = α2_10 := by
  apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
    simp [e2, α2_10, mkA2, Matrix.mul_apply, Fin.sum_univ_three]

lemma e2_1_mul_α2_12 : e2 1 * α2_12 = α2_12 := by
  apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
    simp [e2, α2_12, mkA2, Matrix.mul_apply, Fin.sum_univ_three]

lemma a2_smul_comm (a : A2) (c : ℂ) {M : ModuleCat.{0} A2} (x : M) :
    a • (algebraMap ℂ A2 c • x) = algebraMap ℂ A2 c • (a • x) := by
  rw [← mul_smul, ← Algebra.commutes, mul_smul]

def g0Map (M : ModuleCat.{0} A2) :
    letI := Module.restrictScalars ℂ A2 M; eigSpace (e2 0) M →ₗ[ℂ] eigSpace (e2 1) M :=
  letI := Module.restrictScalars ℂ A2 M
  { toFun := fun x =>
      ⟨α2_10 • x.1, (mul_smul (e2 1) α2_10 x.1).symm.trans (congrArg (· • x.1) e2_1_mul_α2_10)⟩
    map_add' := fun x y => Subtype.ext (smul_add α2_10 x.1 y.1)
    map_smul' := fun c x => Subtype.ext (a2_smul_comm α2_10 c x.1) }

def g2Map (M : ModuleCat.{0} A2) :
    letI := Module.restrictScalars ℂ A2 M; eigSpace (e2 2) M →ₗ[ℂ] eigSpace (e2 1) M :=
  letI := Module.restrictScalars ℂ A2 M
  { toFun := fun x =>
      ⟨α2_12 • x.1, (mul_smul (e2 1) α2_12 x.1).symm.trans (congrArg (· • x.1) e2_1_mul_α2_12)⟩
    map_add' := fun x y => Subtype.ext (smul_add α2_12 x.1 y.1)
    map_smul' := fun c x => Subtype.ext (a2_smul_comm α2_12 c x.1) }

lemma a2_split (M : ModuleCat.{0} A2)
    (W0 W0' : letI := Module.restrictScalars ℂ A2 M; Submodule ℂ (eigSpace (e2 0) M))
    (W1 W1' : letI := Module.restrictScalars ℂ A2 M; Submodule ℂ (eigSpace (e2 1) M))
    (W2 W2' : letI := Module.restrictScalars ℂ A2 M; Submodule ℂ (eigSpace (e2 2) M))
    (hc0 : IsCompl W0 W0') (hc1 : IsCompl W1 W1') (hc2 : IsCompl W2 W2')
    (h01 : ∀ x ∈ W0, g0Map M x ∈ W1) (h21 : ∀ x ∈ W2, g2Map M x ∈ W1)
    (h01' : ∀ x ∈ W0', g0Map M x ∈ W1') (h21' : ∀ x ∈ W2', g2Map M x ∈ W1') :
    ∃ U V : Submodule A2 M, IsCompl U V ∧
      (U = ⊥ ↔ W0 = ⊥ ∧ W1 = ⊥ ∧ W2 = ⊥) ∧ (V = ⊥ ↔ W0' = ⊥ ∧ W1' = ⊥ ∧ W2' = ⊥) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A2 M
  let fam : ∀ (A0 : Submodule ℂ (eigSpace (e2 0) M)) (A1s : Submodule ℂ (eigSpace (e2 1) M))
      (A2s : Submodule ℂ (eigSpace (e2 2) M)) (i : Fin 3), Submodule ℂ (eigSpace (e2 i) M)
    | A0, _, _, 0 => A0 | _, A1s, _, 1 => A1s | _, _, A2s, 2 => A2s
  have hst : ∀ A0 A1s A2s (p0 : ∀ x ∈ A0, g0Map M x ∈ A1s) (p2 : ∀ x ∈ A2s, g2Map M x ∈ A1s)
      (m : A2) (z : M),
      (∀ i, (⟨e2 i • z, by change e2 i • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 i) M) ∈ fam A0 A1s A2s i) →
      ∀ i, (⟨e2 i • (m • z), by change e2 i • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 i) M) ∈ fam A0 A1s A2s i := by
    intro A0 A1s A2s p0 p2 m z hz i
    let z0 : eigSpace (e2 0) M := ⟨e2 0 • z, by change e2 0 • _ = _; rw [← mul_smul, e2_idem]⟩
    let z1 : eigSpace (e2 1) M := ⟨e2 1 • z, by change e2 1 • _ = _; rw [← mul_smul, e2_idem]⟩
    let z2 : eigSpace (e2 2) M := ⟨e2 2 • z, by change e2 2 • _ = _; rw [← mul_smul, e2_idem]⟩
    fin_cases i
    · have hm : e2 0 * m = m.1 0 0 • e2 0 := by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three, m.2.1, m.2.2.1]
      have hq : (⟨e2 0 • (m • z), by change e2 0 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 0) M) =
          m.1 0 0 • z0 := by
        apply Subtype.ext; change e2 0 • (m • z) = _
        rw [← mul_smul, hm, Algebra.smul_def, mul_smul]; rfl
      change (⟨e2 0 • (m • z), _⟩ : eigSpace (e2 0) M) ∈ A0; rw [hq]; exact A0.smul_mem _ (hz 0)
    · have hm : e2 1 * m = m.1 1 0 • (α2_10 * e2 0) + m.1 1 1 • e2 1 + m.1 1 2 • (α2_12 * e2 2) := by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e2, α2_10, α2_12, mkA2, Matrix.mul_apply, Fin.sum_univ_three]
      have hq : (⟨e2 1 • (m • z), by change e2 1 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 1) M) =
          m.1 1 0 • g0Map M z0 + m.1 1 1 • z1 + m.1 1 2 • g2Map M z2 := by
        apply Subtype.ext; change e2 1 • (m • z) = _
        rw [← mul_smul, hm, add_smul, add_smul]; simp only [Algebra.smul_def, mul_smul]; rfl
      change (⟨e2 1 • (m • z), _⟩ : eigSpace (e2 1) M) ∈ A1s; rw [hq]; exact A1s.add_mem (A1s.add_mem (A1s.smul_mem _ (p0 z0 (hz 0)))
        (A1s.smul_mem _ (hz 1))) (A1s.smul_mem _ (p2 z2 (hz 2)))
    · have hm : e2 2 * m = m.1 2 2 • e2 2 := by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
          simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three, m.2.2.2.1, m.2.2.2.2]
      have hq : (⟨e2 2 • (m • z), by change e2 2 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 2) M) =
          m.1 2 2 • z2 := by
        apply Subtype.ext; change e2 2 • (m • z) = _
        rw [← mul_smul, hm, Algebra.smul_def, mul_smul]; rfl
      change (⟨e2 2 • (m • z), _⟩ : eigSpace (e2 2) M) ∈ A2s; rw [hq]; exact A2s.smul_mem _ (hz 2)
  obtain ⟨U, V, hUV, hUb, hVb⟩ := split_three_idem e2 e2_idem e2_orth e2_sum M
    (fam W0 W1 W2) (fam W0' W1' W2') (fun i => by fin_cases i <;> assumption)
    (hst W0 W1 W2 h01 h21) (hst W0' W1' W2' h01' h21')
  exact ⟨U, V, hUV,
    hUb.trans ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i => by fin_cases i <;> assumption⟩,
    hVb.trans ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i => by fin_cases i <;> assumption⟩⟩

lemma a2_iso_of_basis (M : ModuleCat.{0} A2) (k : Fin 6)
    (v0 : eigSpace (e2 0) M) (v1 : eigSpace (e2 1) M) (v2 : eigSpace (e2 2) M)
    (hs0 : letI := Module.restrictScalars ℂ A2 M; Submodule.span ℂ ({v0} : Set _) = ⊤)
    (hs1 : letI := Module.restrictScalars ℂ A2 M; Submodule.span ℂ ({v1} : Set _) = ⊤)
    (hs2 : letI := Module.restrictScalars ℂ A2 M; Submodule.span ℂ ({v2} : Set _) = ⊤)
    (hn0 : dimU2 k 0 = 1 → v0 ≠ 0) (hz0 : dimU2 k 0 = 0 → v0 = 0)
    (hn1 : dimU2 k 1 = 1 → v1 ≠ 0) (hz1 : dimU2 k 1 = 0 → v1 = 0)
    (hn2 : dimU2 k 2 = 1 → v2 ≠ 0) (hz2 : dimU2 k 2 = 0 → v2 = 0)
    (hg0 : g0Map M v0 = if dimU2 k 0 = 1 ∧ dimU2 k 1 = 1 then v1 else 0)
    (hg2 : g2Map M v2 = if dimU2 k 2 = 1 ∧ dimU2 k 1 = 1 then v1 else 0) :
    Nonempty (M ≅ U2 k) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A2 M
  have hsum : ∀ z : M, e2 0 • z + e2 1 • z + e2 2 • z = z := fun z => by
    rw [← add_smul, ← add_smul, e2_sum, one_smul]
  have hsmul : ∀ (m : A2) (a0 a1 a2 : ℂ),
      m • ((a0 • v0).1 + (a1 • v1).1 + (a2 • v2).1) =
        ((m.1 0 0 * a0) • v0).1 +
        ((m.1 1 0 * a0) • g0Map M v0 + (m.1 1 1 * a1) • v1 + (m.1 1 2 * a2) • g2Map M v2).1 +
        ((m.1 2 2 * a2) • v2).1 := by
    intro m a0 a1 a2
    have he0 : m * e2 0 = m.1 0 0 • e2 0 + m.1 1 0 • α2_10 := by
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
        simp [e2, α2_10, mkA2, Matrix.mul_apply, Fin.sum_univ_three, m.2.2.2.1]
    have he1 : m * e2 1 = m.1 1 1 • e2 1 := by
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
        simp [e2, mkA2, Matrix.mul_apply, Fin.sum_univ_three, m.2.1, m.2.2.2.2]
    have he2 : m * e2 2 = m.1 1 2 • α2_12 + m.1 2 2 • e2 2 := by
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
        simp [e2, α2_12, mkA2, Matrix.mul_apply, Fin.sum_univ_three, m.2.2.1]
    have hx0 : m • (a0 • v0).1 = ((m.1 0 0 * a0) • v0).1 + ((m.1 1 0 * a0) • g0Map M v0).1 := by
      rw [← (a0 • v0).2, ← mul_smul, he0, add_smul, Algebra.smul_def, Algebra.smul_def,
        mul_smul, mul_smul, (a0 • v0).2, mul_smul, mul_smul, ← map_smul]; rfl
    have hx1 : m • (a1 • v1).1 = ((m.1 1 1 * a1) • v1).1 := by
      rw [← (a1 • v1).2, ← mul_smul, he1, Algebra.smul_def, mul_smul, (a1 • v1).2, mul_smul]; rfl
    have hx2 : m • (a2 • v2).1 = ((m.1 1 2 * a2) • g2Map M v2).1 + ((m.1 2 2 * a2) • v2).1 := by
      rw [← (a2 • v2).2, ← mul_smul, he2, add_smul, Algebra.smul_def, Algebra.smul_def,
        mul_smul, mul_smul, (a2 • v2).2, mul_smul, mul_smul, ← map_smul]; rfl
    rw [smul_add, smul_add, hx0, hx1, hx2]; simp only [Submodule.coe_add]; abel
  have hpr : ∀ (x0 : eigSpace (e2 0) M) (x1 : eigSpace (e2 1) M) (x2 : eigSpace (e2 2) M),
      e2 0 • (x0.1 + x1.1 + x2.1) = x0.1 ∧
      e2 1 • (x0.1 + x1.1 + x2.1) = x1.1 ∧
      e2 2 • (x0.1 + x1.1 + x2.1) = x2.1 := fun x0 x1 x2 =>
    ⟨by rw [smul_add, smul_add, x0.2,
          show e2 0 • x1.1 = 0 by rw [← x1.2, ← mul_smul, e2_orth (by omega), zero_smul],
          show e2 0 • x2.1 = 0 by rw [← x2.2, ← mul_smul, e2_orth (by omega), zero_smul],
          add_zero, add_zero],
     by rw [smul_add, smul_add, x1.2,
          show e2 1 • x0.1 = 0 by rw [← x0.2, ← mul_smul, e2_orth (by omega), zero_smul],
          show e2 1 • x2.1 = 0 by rw [← x2.2, ← mul_smul, e2_orth (by omega), zero_smul],
          zero_add, add_zero],
     by rw [smul_add, smul_add, x2.2,
          show e2 2 • x0.1 = 0 by rw [← x0.2, ← mul_smul, e2_orth (by omega), zero_smul],
          show e2 2 • x1.1 = 0 by rw [← x1.2, ← mul_smul, e2_orth (by omega), zero_smul],
          zero_add, zero_add]⟩
  choose c0 hc0 using fun z : M => Submodule.mem_span_singleton.mp
    (hs0 ▸ (trivial : (⟨e2 0 • z, by change e2 0 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 0) M) ∈ ⊤))
  choose c1 hc1 using fun z : M => Submodule.mem_span_singleton.mp
    (hs1 ▸ (trivial : (⟨e2 1 • z, by change e2 1 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 1) M) ∈ ⊤))
  choose c2 hc2 using fun z : M => Submodule.mem_span_singleton.mp
    (hs2 ▸ (trivial : (⟨e2 2 • z, by change e2 2 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 2) M) ∈ ⊤))
  have hc0v : ∀ z, (c0 z • v0).1 = e2 0 • z := fun z => congrArg Subtype.val (hc0 z)
  have hc1v : ∀ z, (c1 z • v1).1 = e2 1 • z := fun z => congrArg Subtype.val (hc1 z)
  have hc2v : ∀ z, (c2 z • v2).1 = e2 2 • z := fun z => congrArg Subtype.val (hc2 z)
  let mkAdd : ∀ (a0 b0 a1 b1 a2 b2 : ℂ),
      (((a0 + b0) • v0).1 + ((a1 + b1) • v1).1 + ((a2 + b2) • v2).1) =
      ((a0 • v0).1 + (a1 • v1).1 + (a2 • v2).1) + ((b0 • v0).1 + (b1 • v1).1 + (b2 • v2).1) :=
    fun _ _ _ _ _ _ => by simp only [add_smul, Submodule.coe_add]; abel
  fin_cases k
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U2 0) => (w.v0 • v0).1 + ((0 : ℂ) • v1).1 + ((0 : ℂ) • v2).1
        invFun := fun z => ⟨c0 z, ⟨⟩, ⟨⟩⟩
        left_inv := fun ⟨a, ⟨⟩, ⟨⟩⟩ => Triple.ext
          (smul_left_injective ℂ (hn0 rfl) (Subtype.ext ((hc0v _).trans (hpr _ _ _).1))) rfl rfl
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc1v z, ← hc2v z]
          simp [hc0v z, hz1 rfl, hz2 rfl]
        map_add' := fun u w => by
          have h := mkAdd u.v0 w.v0 0 0 0 0; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv : (m • w).v0 = m.1 0 0 * w.v0 := rfl
          exact (congrArg (fun c : ℂ => (c • v0).1 + ((0 : ℂ) • v1).1 + ((0 : ℂ) • v2).1) hv).trans
            (by simpa [hg0, hg2, dimU2] using (hsmul m w.v0 0 0).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U2 1) => ((0 : ℂ) • v0).1 + (w.v1 • v1).1 + ((0 : ℂ) • v2).1
        invFun := fun z => ⟨⟨⟩, c1 z, ⟨⟩⟩
        left_inv := fun ⟨⟨⟩, a, ⟨⟩⟩ => Triple.ext rfl
          (smul_left_injective ℂ (hn1 rfl) (Subtype.ext ((hc1v _).trans (hpr _ _ _).2.1))) rfl
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc0v z, ← hc2v z]
          simp [hc1v z, hz0 rfl, hz2 rfl]
        map_add' := fun u w => by
          have h := mkAdd 0 0 u.v1 w.v1 0 0; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv : (m • w).v1 = m.1 1 1 * w.v1 := by
            change m.1 1 0 * 0 + m.1 1 1 * w.v1 + m.1 1 2 * 0 = _; ring
          exact (congrArg (fun c : ℂ => ((0 : ℂ) • v0).1 + (c • v1).1 + ((0 : ℂ) • v2).1) hv).trans
            (by simpa [hg0, hg2, dimU2] using (hsmul m 0 w.v1 0).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U2 2) => ((0 : ℂ) • v0).1 + ((0 : ℂ) • v1).1 + (w.v2 • v2).1
        invFun := fun z => ⟨⟨⟩, ⟨⟩, c2 z⟩
        left_inv := fun ⟨⟨⟩, ⟨⟩, a⟩ => Triple.ext rfl rfl
          (smul_left_injective ℂ (hn2 rfl) (Subtype.ext ((hc2v _).trans (hpr _ _ _).2.2)))
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc0v z, ← hc1v z]
          simp [hc2v z, hz0 rfl, hz1 rfl]
        map_add' := fun u w => by
          have h := mkAdd 0 0 0 0 u.v2 w.v2; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv : (m • w).v2 = m.1 2 2 * w.v2 := rfl
          exact (congrArg (fun c : ℂ => ((0 : ℂ) • v0).1 + ((0 : ℂ) • v1).1 + (c • v2).1) hv).trans
            (by simpa [hg0, hg2, dimU2] using (hsmul m 0 0 w.v2).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U2 3) => (w.v0 • v0).1 + (w.v1 • v1).1 + ((0 : ℂ) • v2).1
        invFun := fun z => ⟨c0 z, c1 z, ⟨⟩⟩
        left_inv := fun ⟨a0, a1, ⟨⟩⟩ => Triple.ext
          (smul_left_injective ℂ (hn0 rfl) (Subtype.ext ((hc0v _).trans (hpr _ _ _).1)))
          (smul_left_injective ℂ (hn1 rfl) (Subtype.ext ((hc1v _).trans (hpr _ _ _).2.1))) rfl
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc2v z]
          simp [hc0v z, hc1v z, hz2 rfl]
        map_add' := fun u w => by
          have h := mkAdd u.v0 w.v0 u.v1 w.v1 0 0; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv0 : (m • w).v0 = m.1 0 0 * w.v0 := rfl
          have hv1 : (m • w).v1 = m.1 1 0 * w.v0 + m.1 1 1 * w.v1 := by
            change m.1 1 0 * w.v0 + m.1 1 1 * w.v1 + m.1 1 2 * 0 = _; ring
          exact (congrArg₂ (fun c0 c1 : ℂ => (c0 • v0).1 + (c1 • v1).1 + ((0 : ℂ) • v2).1) hv0 hv1).trans
            (by simpa [hg0, hg2, dimU2, add_smul] using (hsmul m w.v0 w.v1 0).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U2 4) => ((0 : ℂ) • v0).1 + (w.v1 • v1).1 + (w.v2 • v2).1
        invFun := fun z => ⟨⟨⟩, c1 z, c2 z⟩
        left_inv := fun ⟨⟨⟩, a1, a2⟩ => Triple.ext rfl
          (smul_left_injective ℂ (hn1 rfl) (Subtype.ext ((hc1v _).trans (hpr _ _ _).2.1)))
          (smul_left_injective ℂ (hn2 rfl) (Subtype.ext ((hc2v _).trans (hpr _ _ _).2.2)))
        right_inv := fun z => by
          dsimp only; conv_rhs => rw [← hsum z, ← hc0v z]
          simp [hc1v z, hc2v z, hz0 rfl]
        map_add' := fun u w => by
          have h := mkAdd 0 0 u.v1 w.v1 u.v2 w.v2; simp only [zero_add] at h; exact h
        map_smul' := fun m w => by
          have hv1 : (m • w).v1 = m.1 1 1 * w.v1 + m.1 1 2 * w.v2 := by
            change m.1 1 0 * 0 + m.1 1 1 * w.v1 + m.1 1 2 * w.v2 = _; ring
          have hv2 : (m • w).v2 = m.1 2 2 * w.v2 := rfl
          exact (congrArg₂ (fun c1 c2 : ℂ => ((0 : ℂ) • v0).1 + (c1 • v1).1 + (c2 • v2).1) hv1 hv2).trans
            (by simpa [hg0, hg2, dimU2, add_smul] using (hsmul m 0 w.v1 w.v2).symm) }).symm⟩
  · exact ⟨(LinearEquiv.toModuleIso
      { toFun := fun (w : U2 5) => (w.v0 • v0).1 + (w.v1 • v1).1 + (w.v2 • v2).1
        invFun := fun z => ⟨c0 z, c1 z, c2 z⟩
        left_inv := fun ⟨a0, a1, a2⟩ => Triple.ext
          (smul_left_injective ℂ (hn0 rfl) (Subtype.ext ((hc0v _).trans (hpr _ _ _).1)))
          (smul_left_injective ℂ (hn1 rfl) (Subtype.ext ((hc1v _).trans (hpr _ _ _).2.1)))
          (smul_left_injective ℂ (hn2 rfl) (Subtype.ext ((hc2v _).trans (hpr _ _ _).2.2)))
        right_inv := fun z => by dsimp only; rw [hc0v z, hc1v z, hc2v z, hsum]
        map_add' := fun u w => mkAdd u.v0 w.v0 u.v1 w.v1 u.v2 w.v2
        map_smul' := fun m w => by
          have hv0 : (m • w).v0 = m.1 0 0 * w.v0 := rfl
          have hv1 : (m • w).v1 = m.1 1 0 * w.v0 + m.1 1 1 * w.v1 + m.1 1 2 * w.v2 := rfl
          have hv2 : (m • w).v2 = m.1 2 2 * w.v2 := rfl
          have t1 := congrArg₂ (fun c0 c1 : ℂ => (c0 • v0).1 + (c1 • v1).1) hv0 hv1
          exact (congrArg₂ (· + ·) t1 (congrArg (fun c2 : ℂ => (c2 • v2).1) hv2)).trans
            (by simpa [hg0, hg2, dimU2, add_smul] using (hsmul m w.v0 w.v1 w.v2).symm) }).symm⟩

lemma a2_classify_indec_noV0 (M : ModuleCat.{0} A2) (hind : IsIndecomposableMod M)
    (hg2_inj : Function.Injective (g2Map M))
    (hV0 : (⊤ : Submodule ℂ (eigSpace (e2 0) M)) = ⊥) :
    ∃ k : Fin 6, Nonempty (M ≅ U2 k) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A2 M
  let g0 := g0Map M
  let g2 := g2Map M
  have sp0 : ∀ {V : Type} [AddCommGroup V] [Module ℂ V],
      (⊤ : Submodule ℂ V) = ⊥ → Submodule.span ℂ ({(0 : V)} : Set V) = ⊤ :=
    fun h => top_unique (h ▸ bot_le)
  let Im0 := LinearMap.range g0
  let Im2 := LinearMap.range g2
  have hd02 : Disjoint Im0 Im2 := disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun _ ⟨⟨x, hx⟩, _⟩ => by
    have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp (show x ∈ (⊥ : Submodule ℂ (eigSpace (e2 0) M)) from
      hV0 ▸ (Submodule.mem_top : x ∈ ⊤))
    rw [← hx, hx0, map_zero])
  obtain ⟨Q1, _, hdQ1, hsQ1⟩ := exists_rel_compl (le_top : Im0 ⊔ Im2 ≤ ⊤)
  by_cases hV2 : (⊤ : Submodule ℂ (eigSpace (e2 2) M)) ≠ ⊥
  · obtain ⟨v2, _, hv20⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV2
    have hv10 : g2 v2 ≠ 0 := fun h => hv20 (hg2_inj (h.trans (map_zero g2).symm))
    let L2 := Submodule.span ℂ ({v2} : Set _)
    obtain ⟨R2, _, hdR2, hsR2⟩ := exists_rel_compl (le_top : L2 ≤ ⊤)
    have hc2 : IsCompl L2 R2 := ⟨hdR2, codisjoint_iff.mpr hsR2⟩
    let L1 := Submodule.span ℂ ({g2 v2} : Set _)
    let R1 := R2.map g2 ⊔ Q1
    have hIm0 : Im0 = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨x, hx⟩ => by
      rw [← hx, show x = 0 from (Submodule.mem_bot ℂ).mp (hV0 ▸ trivial), map_zero]
    have hc1 : IsCompl L1 R1 := by
      refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y ⟨hyL, hyR⟩ => ?_),
        codisjoint_iff.mpr ?_⟩
      · have hy2 : y ∈ Im2 := ((Submodule.span_singleton_le_iff_mem _ _).mpr (show g2 v2 ∈ Im2 from ⟨v2, rfl⟩)) hyL
        obtain ⟨_, ⟨x, hxR, rfl⟩, q, hq, haq⟩ := Submodule.mem_sup.mp hyR
        have hq0 : q = 0 := hdQ1.le_bot
          ⟨by have : y - g2 x = q := by rw [← haq]; abel
              rw [← this]; exact Submodule.mem_sup_right (sub_mem hy2 ⟨x, rfl⟩), hq⟩
        rcases Submodule.mem_span_singleton.mp hyL with ⟨c, hcy⟩
        have hcx : c • v2 = x := hg2_inj ((map_smul g2 c v2).trans (hcy.trans (by rw [← haq, hq0, add_zero])))
        have hx0 : x = 0 := hdR2.le_bot ⟨hcx ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, hxR⟩
        rw [← haq, hq0, hx0, map_zero, add_zero]
      · have heq : L1 ⊔ R2.map g2 = Im2 :=
          le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (show g2 v2 ∈ Im2 from ⟨v2, rfl⟩))
              (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩))
            (by rintro _ ⟨x, rfl⟩
                obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hsR2.symm ▸ (trivial : x ∈ ⊤))
                rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
                rw [map_add, map_smul]
                exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ⟨b, hb, rfl⟩)
        rw [show L1 ⊔ R1 = (L1 ⊔ R2.map g2) ⊔ Q1 from (sup_assoc _ _ _).symm, heq,
          show Im2 ⊔ Q1 = (Im0 ⊔ Im2) ⊔ Q1 by simp [hIm0], hsQ1]
    obtain ⟨U, V, hUV, hUb, hVb⟩ := a2_split M ⊥ ⊤ L1 R1 L2 R2 isCompl_bot_top hc1 hc2
      (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _)
      (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                      exact Submodule.mem_span_singleton.mpr ⟨c, (map_smul g2 c v2).symm⟩)
      (fun x _ => by rw [show x = 0 from (Submodule.mem_bot ℂ).mp (hV0 ▸ trivial), map_zero]; exact R1.zero_mem)
      (fun x hx => Submodule.mem_sup_left ⟨x, hx, rfl⟩)
    obtain ⟨_, hR1, hR2⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
      hv20 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).2.2 ▸ Submodule.mem_span_singleton_self v2)))
    exact ⟨4, a2_iso_of_basis M 4 0 (g2 v2) v2 (sp0 hV0)
      (by simpa [hR1] using hc1.sup_eq_top) (by simpa [hR2] using hc2.sup_eq_top)
      (fun h => (f01_ne h).elim) (fun _ => rfl) (fun _ => hv10) (fun h => (f10_ne h).elim)
      (fun _ => hv20) (fun h => (f10_ne h).elim) (map_zero _) rfl⟩
  · push Not at hV2
    have := hind.1
    obtain ⟨z, hz0⟩ := exists_ne (0 : M)
    let v1 : eigSpace (e2 1) M := ⟨e2 1 • z, by change e2 1 • _ = _; rw [← mul_smul, e2_idem]⟩
    have hv10 : v1 ≠ 0 := fun h => hz0 (by
      have hs : e2 0 • z + e2 1 • z + e2 2 • z = z := by
        rw [← add_smul, ← add_smul, e2_sum, one_smul]
      have z0 : e2 0 • z = 0 := congrArg Subtype.val ((Submodule.mem_bot ℂ).mp (show (⟨e2 0 • z, by change e2 0 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 0) M) ∈ (⊥ : Submodule ℂ (eigSpace (e2 0) M)) from hV0 ▸ (Submodule.mem_top : (⟨e2 0 • z, by change e2 0 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 0) M) ∈ ⊤)))
      have z2 : e2 2 • z = 0 := congrArg Subtype.val ((Submodule.mem_bot ℂ).mp (show (⟨e2 2 • z, by change e2 2 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 2) M) ∈ (⊥ : Submodule ℂ (eigSpace (e2 2) M)) from hV2 ▸ (Submodule.mem_top : (⟨e2 2 • z, by change e2 2 • _ = _; rw [← mul_smul, e2_idem]⟩ : eigSpace (e2 2) M) ∈ ⊤)))
      rw [← hs, z0, show e2 1 • z = 0 from congrArg Subtype.val h, z2, add_zero, add_zero])
    let L1 := Submodule.span ℂ ({v1} : Set _)
    obtain ⟨R1, _, hdR1, hsR1⟩ := exists_rel_compl (le_top : L1 ≤ ⊤)
    have hc1 : IsCompl L1 R1 := ⟨hdR1, codisjoint_iff.mpr hsR1⟩
    obtain ⟨U, V, hUV, hUb, hVb⟩ := a2_split M ⊥ ⊤ L1 R1 ⊥ ⊤ isCompl_bot_top hc1 isCompl_bot_top
      (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _) (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _)
      (fun x _ => by rw [show x = 0 from (Submodule.mem_bot ℂ).mp (hV0 ▸ trivial), map_zero]; exact R1.zero_mem)
      (fun x _ => by rw [show x = 0 from (Submodule.mem_bot ℂ).mp (hV2 ▸ trivial), map_zero]; exact R1.zero_mem)
    obtain ⟨_, hR1, _⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
      hv10 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).2.1 ▸ Submodule.mem_span_singleton_self v1)))
    exact ⟨1, a2_iso_of_basis M 1 0 v1 0 (sp0 hV0)
      (by simpa [hR1] using hc1.sup_eq_top) (sp0 hV2)
      (fun h => (f01_ne h).elim) (fun _ => rfl) (fun _ => hv10) (fun h => (f10_ne h).elim)
      (fun h => (f01_ne h).elim) (fun _ => rfl) (map_zero _) (map_zero _)⟩

lemma a2_classify_indec_disj (M : ModuleCat.{0} A2) (hind : IsIndecomposableMod M)
    (hg0_inj : Function.Injective (g0Map M)) (hg2_inj : Function.Injective (g2Map M))
    (hd02 : Disjoint (LinearMap.range (g0Map M)) (LinearMap.range (g2Map M))) :
    ∃ k : Fin 6, Nonempty (M ≅ U2 k) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A2 M
  let g0 := g0Map M
  let g2 := g2Map M
  have sp0 : ∀ {V : Type} [AddCommGroup V] [Module ℂ V],
      (⊤ : Submodule ℂ V) = ⊥ → Submodule.span ℂ ({(0 : V)} : Set V) = ⊤ :=
    fun h => top_unique (h ▸ bot_le)
  let Im0 := LinearMap.range g0
  let Im2 := LinearMap.range g2
  obtain ⟨Q1, _, hdQ1, hsQ1⟩ := exists_rel_compl (le_top : Im0 ⊔ Im2 ≤ ⊤)
  by_cases hV0 : (⊤ : Submodule ℂ (eigSpace (e2 0) M)) ≠ ⊥
  · obtain ⟨v0, _, hv00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    have hv10 : g0 v0 ≠ 0 := fun h => hv00 (hg0_inj (h.trans (map_zero g0).symm))
    let L0 := Submodule.span ℂ ({v0} : Set _)
    obtain ⟨R0, _, hdR0, hsR0⟩ := exists_rel_compl (le_top : L0 ≤ ⊤)
    have hc0 : IsCompl L0 R0 := ⟨hdR0, codisjoint_iff.mpr hsR0⟩
    let L1 := Submodule.span ℂ ({g0 v0} : Set _)
    let R1 := (R0.map g0 ⊔ Im2) ⊔ Q1
    have hc1 : IsCompl L1 R1 := by
      refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y ⟨hyL, hyR⟩ => ?_),
        codisjoint_iff.mpr ?_⟩
      · have hy0 : y ∈ Im0 := ((Submodule.span_singleton_le_iff_mem _ _).mpr (show g0 v0 ∈ Im0 from ⟨v0, rfl⟩)) hyL
        obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.mp hyR
        have hq0 : q = 0 := hdQ1.le_bot
          ⟨by have : y - a = q := by rw [← haq]; abel
              rw [← this]; exact sub_mem (Submodule.mem_sup_left hy0)
                ((sup_le (show R0.map g0 ≤ Im0 ⊔ Im2 by rintro _ ⟨x, _, rfl⟩; exact Submodule.mem_sup_left ⟨x, rfl⟩) (le_sup_right : Im2 ≤ Im0 ⊔ Im2)) ha), hq⟩
        obtain ⟨_, ⟨x, hxR, rfl⟩, w, hw, hbw⟩ := Submodule.mem_sup.mp
          (show y ∈ R0.map g0 ⊔ Im2 by rw [← haq, hq0, add_zero]; exact ha)
        have hw0 : w = 0 := hd02.le_bot
          ⟨by have : y - g0 x = w := by rw [← hbw]; abel
              rw [← this]; exact sub_mem hy0 ⟨x, rfl⟩, hw⟩
        rcases Submodule.mem_span_singleton.mp hyL with ⟨c, hcy⟩
        have hcx : c • v0 = x := hg0_inj ((map_smul g0 c v0).trans (hcy.trans (by rw [← hbw, hw0, add_zero])))
        have hx0 : x = 0 := hdR0.le_bot ⟨hcx ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, hxR⟩
        rw [← hbw, hw0, hx0, map_zero, add_zero]
      · have heq : L1 ⊔ R0.map g0 = Im0 :=
          le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (show g0 v0 ∈ Im0 from ⟨v0, rfl⟩))
              (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩))
            (by rintro _ ⟨x, rfl⟩
                obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hsR0.symm ▸ (trivial : x ∈ ⊤))
                rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
                rw [map_add, map_smul]
                exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ⟨b, hb, rfl⟩)
        rw [show L1 ⊔ R1 = ((L1 ⊔ R0.map g0) ⊔ Im2) ⊔ Q1 by dsimp [R1]; simp only [sup_assoc], heq, hsQ1]
    obtain ⟨U, V, hUV, hUb, hVb⟩ := a2_split M L0 R0 L1 R1 ⊥ ⊤ hc0 hc1 isCompl_bot_top
      (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                      exact Submodule.mem_span_singleton.mpr ⟨c, (map_smul g0 c v0).symm⟩)
      (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _)
      (fun x hx => Submodule.mem_sup_left (Submodule.mem_sup_left ⟨x, hx, rfl⟩))
      (fun x _ => Submodule.mem_sup_left (Submodule.mem_sup_right ⟨x, rfl⟩))
    obtain ⟨hR0, hR1, hR2⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
      hv00 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).1 ▸ Submodule.mem_span_singleton_self v0)))
    exact ⟨3, a2_iso_of_basis M 3 v0 (g0 v0) 0
      (by simpa [hR0] using hc0.sup_eq_top) (by simpa [hR1] using hc1.sup_eq_top)
      (sp0 hR2) (fun _ => hv00) (fun h => (f10_ne h).elim) (fun _ => hv10) (fun h => (f10_ne h).elim)
      (fun h => (f01_ne h).elim) (fun _ => rfl) rfl (map_zero _)⟩
  · push Not at hV0
    exact a2_classify_indec_noV0 M hind hg2_inj hV0

lemma a2_overlap_abstract {V0 V1 V2 : Type}
    [AddCommGroup V0] [Module ℂ V0]
    [AddCommGroup V1] [Module ℂ V1]
    [AddCommGroup V2] [Module ℂ V2]
    (g0 : V0 →ₗ[ℂ] V1) (g2 : V2 →ₗ[ℂ] V1) (v0 : V0) (v2 : V2)
    (h02 : g0 v0 = g2 v2) (hv10 : g0 v0 ≠ 0)
    (hsplit : ∀ (W0 W0' : Submodule ℂ V0) (W1 W1' : Submodule ℂ V1) (W2 W2' : Submodule ℂ V2),
      IsCompl W0 W0' → IsCompl W1 W1' → IsCompl W2 W2' →
      (∀ x ∈ W0, g0 x ∈ W1) → (∀ x ∈ W2, g2 x ∈ W1) →
      (∀ x ∈ W0', g0 x ∈ W1') → (∀ x ∈ W2', g2 x ∈ W1') →
      (W0 = ⊥ ∧ W1 = ⊥ ∧ W2 = ⊥) ∨ (W0' = ⊥ ∧ W1' = ⊥ ∧ W2' = ⊥)) :
    v0 ≠ 0 ∧ v2 ≠ 0 ∧
      Submodule.span ℂ ({v0} : Set V0) = ⊤ ∧
      Submodule.span ℂ ({g0 v0} : Set V1) = ⊤ ∧
      Submodule.span ℂ ({v2} : Set V2) = ⊤ := by
  have hv00 : v0 ≠ 0 := fun h => hv10 (by rw [h, map_zero])
  have hv20 : v2 ≠ 0 := fun h => hv10 (by rw [h02, h, map_zero])
  obtain ⟨R1, hc1⟩ := Submodule.exists_isCompl (Submodule.span ℂ ({g0 v0} : Set V1))
  have mkC : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (g : W →ₗ[ℂ] V1) (w : W),
      g w = g0 v0 → IsCompl (Submodule.span ℂ ({w} : Set W)) (R1.comap g) := fun g w hgw => by
    refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxL, hxR⟩ => ?_),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x => ?_)⟩
    · rcases Submodule.mem_span_singleton.mp hxL with ⟨c, rfl⟩
      have h0 : c • g0 v0 = 0 := hc1.disjoint.le_bot
        ⟨Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
          by change g (c • w) ∈ R1 at hxR; rwa [map_smul, hgw] at hxR⟩
      exact (smul_eq_zero.mp h0).resolve_right hv10 ▸ zero_smul ℂ w
    · obtain ⟨a, ha, b, hb, hab⟩ :=
        Submodule.mem_sup.mp (hc1.sup_eq_top.symm ▸ (trivial : g x ∈ ⊤))
      rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [← add_sub_cancel (c • w) x]
      refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ?_
      show g (x - c • w) ∈ R1
      rw [map_sub, map_smul, hgw, show g x - c • g0 v0 = b by rw [← hab]; abel]
      exact hb
  have hc0 := mkC g0 v0 rfl
  have hc2 := mkC g2 v2 h02.symm
  rcases hsplit _ _ _ _ _ _ hc0 hc1 hc2
    (fun x hx => by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, (map_smul g0 c v0).symm⟩)
    (fun x hx => by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, h02]⟩)
    (fun _ hx => hx) (fun _ hx => hx) with ⟨_, hL1, _⟩ | ⟨hR0, hR1, hR2⟩
  · exact (hv10 ((Submodule.mem_bot ℂ).mp (hL1 ▸ Submodule.mem_span_singleton_self _))).elim
  · refine ⟨hv00, hv20, ?_, ?_, ?_⟩
    · have h := hc0.sup_eq_top; rwa [hR0, sup_bot_eq] at h
    · have h := hc1.sup_eq_top; rwa [hR1, sup_bot_eq] at h
    · have h := hc2.sup_eq_top; rwa [hR2, sup_bot_eq] at h

lemma a2_classify_indec_overlap (M : ModuleCat.{0} A2) (hind : IsIndecomposableMod M)
    (v0 : eigSpace (e2 0) M) (v2 : eigSpace (e2 2) M)
    (h02 : g0Map M v0 = g2Map M v2) (hv10 : g0Map M v0 ≠ 0) :
    Nonempty (M ≅ U2 5) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A2 M
  obtain ⟨hv00, hv20, hs0, hs1, hs2⟩ :=
    a2_overlap_abstract (g0Map M) (g2Map M) v0 v2 h02 hv10
      (fun W0 W0' W1 W1' W2 W2' c0 c1 c2 a0 a2 b0 b2 => by
        obtain ⟨U, V, hUV, hUb, hVb⟩ := a2_split M W0 W0' W1 W1' W2 W2' c0 c1 c2 a0 a2 b0 b2
        exact (hind.2 U V hUV).imp hUb.mp hVb.mp)
  exact a2_iso_of_basis M 5 v0 (g0Map M v0) v2 hs0 hs1 hs2
    (fun _ => hv00) (fun h => (f10_ne h).elim)
    (fun _ => hv10) (fun h => (f10_ne h).elim)
    (fun _ => hv20) (fun h => (f10_ne h).elim)
    (if_pos ⟨rfl, rfl⟩).symm (h02.symm.trans (if_pos ⟨rfl, rfl⟩).symm)

lemma a2_classify_indec_both_inj (M : ModuleCat.{0} A2) (hind : IsIndecomposableMod M)
    (hg0_inj : Function.Injective (g0Map M)) (hg2_inj : Function.Injective (g2Map M)) :
    ∃ k : Fin 6, Nonempty (M ≅ U2 k) := by
  by_cases hInt : ∃ (v0 : eigSpace (e2 0) M) (v2 : eigSpace (e2 2) M),
      g0Map M v0 = g2Map M v2 ∧ g0Map M v0 ≠ 0
  · rcases hInt with ⟨v0, v2, h02, hv10⟩
    exact ⟨5, a2_classify_indec_overlap M hind v0 v2 h02 hv10⟩
  · refine a2_classify_indec_disj M hind hg0_inj hg2_inj
      (disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y ⟨⟨v0, hv0⟩, ⟨v2, hv2⟩⟩ => ?_))
    by_contra hy
    exact hInt ⟨v0, v2, hv0.trans hv2.symm, fun h => hy (hv0.symm.trans h)⟩

lemma a2_classify_indec (M : ModuleCat.{0} A2) (hind : IsIndecomposableMod M) :
    ∃ k : Fin 6, Nonempty (M ≅ U2 k) := by
  let _ : Module ℂ M := Module.restrictScalars ℂ A2 M
  let g0 := g0Map M; let g2 := g2Map M
  have sp0 : ∀ {V : Type} [AddCommGroup V] [Module ℂ V],
      (⊤ : Submodule ℂ V) = ⊥ → Submodule.span ℂ ({(0 : V)} : Set V) = ⊤ := fun h => by simp [h]
  by_cases hK0 : LinearMap.ker g0 ≠ ⊥
  · obtain ⟨v, hvk, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    let L0 := Submodule.span ℂ ({v} : Set _)
    obtain ⟨R0, _, hd, hs⟩ := exists_rel_compl (le_top : L0 ≤ ⊤)
    have hc0 : IsCompl L0 R0 := ⟨hd, codisjoint_iff.mpr hs⟩
    obtain ⟨U, V, hUV, hUb, hVb⟩ := a2_split M L0 R0 ⊥ ⊤ ⊥ ⊤ hc0 isCompl_bot_top isCompl_bot_top
      (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                      rw [map_smul, show g0 v = 0 from hvk, smul_zero]; exact Submodule.zero_mem _)
      (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _) (fun _ _ => trivial) (fun _ _ => trivial)
    obtain ⟨hR0, h1, h2⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
      hv0 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).1 ▸ Submodule.mem_span_singleton_self v)))
    exact ⟨0, a2_iso_of_basis M 0 v 0 0 (by simpa [hR0] using hc0.sup_eq_top)
      (sp0 h1) (sp0 h2) (fun _ => hv0) (fun h => (f10_ne h).elim)
      (fun h => (f01_ne h).elim) (fun _ => rfl) (fun h => (f01_ne h).elim) (fun _ => rfl)
      (by simpa using (show g0 v = 0 from hvk)) (map_zero _)⟩
  · push Not at hK0; have hg0_inj : Function.Injective g0 := LinearMap.ker_eq_bot.mp hK0
    by_cases hK2 : LinearMap.ker g2 ≠ ⊥
    · obtain ⟨v, hvk, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK2
      let L2 := Submodule.span ℂ ({v} : Set _)
      obtain ⟨R2, _, hd, hs⟩ := exists_rel_compl (le_top : L2 ≤ ⊤)
      have hc2 : IsCompl L2 R2 := ⟨hd, codisjoint_iff.mpr hs⟩
      obtain ⟨U, V, hUV, hUb, hVb⟩ := a2_split M ⊥ ⊤ ⊥ ⊤ L2 R2 isCompl_bot_top isCompl_bot_top hc2
        (fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _)
        (fun x hx => by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
                        rw [map_smul, show g2 v = 0 from hvk, smul_zero]; exact Submodule.zero_mem _)
        (fun _ _ => trivial) (fun _ _ => trivial)
      obtain ⟨h0, h1, hR2⟩ := hVb.mp ((hind.2 U V hUV).resolve_left fun h =>
        hv0 ((Submodule.mem_bot ℂ).mp ((hUb.mp h).2.2 ▸ Submodule.mem_span_singleton_self v)))
      exact ⟨2, a2_iso_of_basis M 2 0 0 v (sp0 h0) (sp0 h1)
        (by simpa [hR2] using hc2.sup_eq_top) (fun h => (f01_ne h).elim) (fun _ => rfl)
        (fun h => (f01_ne h).elim) (fun _ => rfl) (fun _ => hv0) (fun h => (f10_ne h).elim)
        (map_zero _) (by simpa using (show g2 v = 0 from hvk))⟩
    · push Not at hK2; have hg2_inj : Function.Injective g2 := LinearMap.ker_eq_bot.mp hK2
      exact a2_classify_indec_both_inj M hind hg0_inj hg2_inj

lemma a2_repFinite : IsRepresentationFinite A2 :=
  ⟨6, U2, fun M _ hind => a2_classify_indec M hind⟩

lemma a2_hereditary : IsHereditaryRing A2 := by
  intro I
  have : Module.Finite A2 I := by
    have : FiniteDimensional ℂ (I.restrictScalars ℂ) := inferInstance
    exact Module.Finite.of_restrictScalars_finite ℂ A2 I
  obtain ⟨k, W, hW, ⟨eW⟩⟩ := exists_indec_decomp (ModuleCat.of A2 I)
  have hproj : ∀ i : Fin k, Module.Projective A2 (W i) := fun i => by
    obtain ⟨c, ⟨ec⟩⟩ := a2_classify_indec (W i) (hW i)
    let g : U2 c →ₗ[A2] A2 := (I.subtype.comp
      (eW.inv.hom.comp (LinearMap.single A2 (fun j => (W j : Type)) i))).comp ec.inv.hom
    have hg : Function.Injective g :=
      Subtype.val_injective.comp (eW.toLinearEquiv.symm.injective.comp
        ((Pi.single_injective (M := fun j => (W j : Type)) i).comp ec.toLinearEquiv.symm.injective))
    match c, ec, g, hg with
    | 0, ec, g, hg =>
      exfalso
      let u : U2 0 := ⟨1, ⟨⟩, ⟨⟩⟩
      have h0 : e2 0 * g u = g u := (map_smul g (e2 0) u).symm.trans
        (congrArg g (Triple.ext (one_mul 1) rfl rfl))
      have hu10 : α2_10 • u = 0 := Triple.ext (zero_mul 1) rfl rfl
      have h10 : α2_10 * g u = 0 :=
        (map_smul g α2_10 u).symm.trans ((congrArg g hu10).trans (map_zero g))
      have hgu : g u = 0 := by
        apply Subtype.ext; ext r s
        have a : ((e2 0).1 * (g u).1) r s = (g u).1 r s := congrArg (fun y : A2 => y.1 r s) h0
        have b : (α2_10.1 * (g u).1) 1 s = 0 := congrArg (fun y : A2 => y.1 1 s) h10
        simp only [e2, α2_10, mkA2, Matrix.mul_apply, Fin.sum_univ_three] at a b
        fin_cases r <;> (simp at a b ⊢; first | exact a.symm | exact b)
      exact one_ne_zero (congrArg Triple.v0 (hg (hgu.trans (map_zero g).symm)))
    | 1, ec, g, hg =>
      have : Module.Projective A2 (U2 1) := proj_U2_1
      exact Module.Projective.of_equiv ec.toLinearEquiv.symm
    | 2, ec, g, hg =>
      exfalso
      let u : U2 2 := ⟨⟨⟩, ⟨⟩, 1⟩
      have h2 : e2 2 * g u = g u := (map_smul g (e2 2) u).symm.trans
        (congrArg g (Triple.ext rfl rfl (one_mul 1)))
      have hu12 : α2_12 • u = 0 := Triple.ext rfl rfl (zero_mul 1)
      have h12 : α2_12 * g u = 0 :=
        (map_smul g α2_12 u).symm.trans ((congrArg g hu12).trans (map_zero g))
      have hgu : g u = 0 := by
        apply Subtype.ext; ext r s
        have a : ((e2 2).1 * (g u).1) r s = (g u).1 r s := congrArg (fun y : A2 => y.1 r s) h2
        have b : (α2_12.1 * (g u).1) 1 s = 0 := congrArg (fun y : A2 => y.1 1 s) h12
        simp only [e2, α2_12, mkA2, Matrix.mul_apply, Fin.sum_univ_three] at a b
        fin_cases r <;> (simp at a b ⊢; first | exact a.symm | exact b)
      exact one_ne_zero (congrArg Triple.v2 (hg (hgu.trans (map_zero g).symm)))
    | 3, ec, g, hg =>
      have : Module.Projective A2 (U2 3) := proj_U2_3
      exact Module.Projective.of_equiv ec.toLinearEquiv.symm
    | 4, ec, g, hg =>
      have : Module.Projective A2 (U2 4) := proj_U2_4
      exact Module.Projective.of_equiv ec.toLinearEquiv.symm
    | 5, ec, g, hg =>
      exfalso
      let u0 : U2 5 := ⟨1, 0, 0⟩; let u1 : U2 5 := ⟨0, 1, 0⟩; let u2 : U2 5 := ⟨0, 0, 1⟩
      have ha : α2_10 * g u0 = g u1 := (map_smul g α2_10 u0).symm.trans
        (congrArg g (Triple.ext (zero_mul 1) (show (1 : ℂ) * 1 + 0 * 0 + 0 * 0 = 1 by ring) (zero_mul 0)))
      have hb : α2_12 * g u2 = g u1 := (map_smul g α2_12 u2).symm.trans
        (congrArg g (Triple.ext (zero_mul 0) (show (0 : ℂ) * 0 + 0 * 0 + 1 * 1 = 1 by ring) (zero_mul 1)))
      have hgu : g u1 = 0 := by
        apply Subtype.ext; ext r s
        have h1 : (α2_10.1 * (g u0).1) r s = (g u1).1 r s := congrArg (fun y : A2 => y.1 r s) ha
        have h2 : (α2_12.1 * (g u2).1) r s = (g u1).1 r s := congrArg (fun y : A2 => y.1 r s) hb
        obtain ⟨p0_01, p0_02, p0_20, p0_21⟩ := (g u0).2
        obtain ⟨p2_01, p2_02, p2_20, p2_21⟩ := (g u2).2
        simp only [α2_10, α2_12, mkA2, Matrix.mul_apply, Fin.sum_univ_three] at h1 h2
        fin_cases r <;> fin_cases s <;> (
          simp at h1 h2 ⊢
          first
          | exact h1.symm.trans p0_01
          | exact h1.symm.trans p0_02
          | exact h2.symm.trans p2_20
          | exact h2.symm.trans p2_21
          | exact h1.symm)
      exact one_ne_zero (congrArg Triple.v1 (hg (hgu.trans (map_zero g).symm)))
  have := proj_fin_pi (fun i => (W i : Type)) hproj
  exact Module.Projective.of_equiv eW.toLinearEquiv.symm

def resU2 : (k : Fin 6) → ProjRes A2 (U2 k)
  | 1 => ProjRes.ofProjective (U2 1) proj_U2_1
  | 3 => ProjRes.ofProjective (U2 3) proj_U2_3
  | 4 => ProjRes.ofProjective (U2 4) proj_U2_4
  | 0 =>
    { X₁ := U2 1, X₂ := U2 3, proj₁ := proj_U2_1, proj₂ := proj_U2_3
      f := ModuleCat.ofHom (R := A2) (X := U2 1) (Y := U2 3)
        { toFun := fun v => ⟨0, v.v1, ⟨⟩⟩
          map_add' := fun _ _ => Triple.ext (add_zero 0).symm rfl rfl
          map_smul' := fun m v => Triple.ext (mul_zero _).symm rfl rfl }
      g := ModuleCat.ofHom (R := A2) (X := U2 3) (Y := U2 0)
        { toFun := fun v => ⟨v.v0, ⟨⟩, ⟨⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      inj := fun _ _ h => Triple.ext rfl (congrArg (fun z : Triple ℂ ℂ PUnit => z.v1) h) rfl
      surj := fun w => ⟨⟨w.v0, 0, ⟨⟩⟩, rfl⟩
      exact := fun v =>
        ⟨fun hv => ⟨⟨⟨⟩, v.v1, ⟨⟩⟩, Triple.ext (congrArg Triple.v0 hv).symm rfl rfl⟩,
         fun ⟨_, hu⟩ => hu ▸ rfl⟩ }
  | 2 =>
    { X₁ := U2 1, X₂ := U2 4, proj₁ := proj_U2_1, proj₂ := proj_U2_4
      f := ModuleCat.ofHom (R := A2) (X := U2 1) (Y := U2 4)
        { toFun := fun v => ⟨⟨⟩, v.v1, 0⟩
          map_add' := fun _ _ => Triple.ext rfl rfl (add_zero 0).symm
          map_smul' := fun m v => Triple.ext rfl rfl (mul_zero _).symm }
      g := ModuleCat.ofHom (R := A2) (X := U2 4) (Y := U2 2)
        { toFun := fun v => ⟨⟨⟩, ⟨⟩, v.v2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      inj := fun _ _ h => Triple.ext rfl (congrArg (fun z : Triple PUnit ℂ ℂ => z.v1) h) rfl
      surj := fun w => ⟨⟨⟨⟩, 0, w.v2⟩, rfl⟩
      exact := fun v =>
        ⟨fun hv => ⟨⟨⟨⟩, v.v1, ⟨⟩⟩, Triple.ext rfl rfl (congrArg Triple.v2 hv).symm⟩,
         fun ⟨_, hu⟩ => hu ▸ rfl⟩ }
  | 5 =>
    { X₁ := U2 1, X₂ := ModuleCat.of A2 ((U2 3 : Type) × (U2 4 : Type))
      proj₁ := proj_U2_1
      proj₂ := by have := proj_U2_3; have := proj_U2_4; exact inferInstance
      f := ModuleCat.ofHom (R := A2) (X := U2 1) (Y := ModuleCat.of A2 ((U2 3 : Type) × (U2 4 : Type)))
        { toFun := fun v => (⟨0, v.v1, ⟨⟩⟩, ⟨⟨⟩, -v.v1, 0⟩)
          map_add' := fun _ _ => Prod.ext (Triple.ext (add_zero 0).symm rfl rfl)
            (Triple.ext rfl (neg_add _ _) (add_zero 0).symm)
          map_smul' := fun m v => Prod.ext
            (Triple.ext (mul_zero _).symm rfl rfl)
            (Triple.ext rfl
              (show -(m.1 1 0 * 0 + m.1 1 1 * v.v1 + m.1 1 2 * 0) =
                m.1 1 0 * 0 + m.1 1 1 * (-v.v1) + m.1 1 2 * 0 by ring)
              (mul_zero _).symm) }
      g := ModuleCat.ofHom (R := A2) (X := ModuleCat.of A2 ((U2 3 : Type) × (U2 4 : Type))) (Y := U2 5)
        { toFun := fun p => ⟨p.1.v0, p.1.v1 + p.2.v1, p.2.v2⟩
          map_add' := fun p q => Triple.ext rfl (add_add_add_comm p.1.v1 q.1.v1 p.2.v1 q.2.v1) rfl
          map_smul' := fun m p => Triple.ext rfl
            (show (m.1 1 0 * p.1.v0 + m.1 1 1 * p.1.v1 + m.1 1 2 * 0) +
                (m.1 1 0 * 0 + m.1 1 1 * p.2.v1 + m.1 1 2 * p.2.v2) =
                m.1 1 0 * p.1.v0 + m.1 1 1 * (p.1.v1 + p.2.v1) + m.1 1 2 * p.2.v2 by ring) rfl }
      inj := fun _ _ h => Triple.ext rfl (congrArg (fun p : (U2 3 : Type) × (U2 4 : Type) => p.1.v1) h) rfl
      surj := fun w => ⟨(⟨w.v0, w.v1, ⟨⟩⟩, ⟨⟨⟩, 0, w.v2⟩),
        Triple.ext rfl (add_zero _) rfl⟩
      exact := fun p =>
        ⟨fun hp => ⟨⟨⟨⟩, p.1.v1, ⟨⟩⟩, Prod.ext
            (Triple.ext (congrArg (fun z : Triple ℂ ℂ ℂ => z.v0) hp).symm rfl rfl)
            (Triple.ext rfl (eq_neg_of_add_eq_zero_right (congrArg (fun z : Triple ℂ ℂ ℂ => z.v1) hp)).symm
              (congrArg (fun z : Triple ℂ ℂ ℂ => z.v2) hp).symm)⟩,
         fun ⟨u, hu⟩ => by rw [← hu]; exact Triple.ext rfl (add_neg_cancel u.v1) rfl⟩ }

lemma finDim_resU2 (k : Fin 6) (N : ModuleCat.{0} A2) [Module.Finite A2 N] :
    FiniteDimensional ℂ ((resU2 k).X₁ ⟶ N) ∧ FiniteDimensional ℂ ((resU2 k).X₂ ⟶ N) := by
  have : FiniteDimensional ℂ (U2 3 ⟶ N) :=
    have := finiteDim_hom_idem (e2 0) (e2_idem 0) N; (homCongrLeft isoP2_0 N).finiteDimensional
  have : FiniteDimensional ℂ (U2 1 ⟶ N) :=
    have := finiteDim_hom_idem (e2 1) (e2_idem 1) N; (homCongrLeft isoP2_1 N).finiteDimensional
  have : FiniteDimensional ℂ (U2 4 ⟶ N) :=
    have := finiteDim_hom_idem (e2 2) (e2_idem 2) N; (homCongrLeft isoP2_2 N).finiteDimensional
  have : FiniteDimensional ℂ (ModuleCat.of A2 (U2 3 × U2 4) ⟶ N) :=
    (prodHomEquiv (U2 3) (U2 4) N).symm.finiteDimensional
  have hP : FiniteDimensional ℂ (ModuleCat.of A2 PUnit.{1} ⟶ N) := by
    have : Subsingleton (ModuleCat.of A2 PUnit.{1} ⟶ N) :=
      ⟨fun u v => by apply ModuleCat.hom_ext; ext ⟨⟩; exact (map_zero u.hom).trans (map_zero v.hom).symm⟩
    infer_instance
  match k with
  | 0 =>
    exact ⟨‹FiniteDimensional ℂ (U2 1 ⟶ N)›, ‹FiniteDimensional ℂ (U2 3 ⟶ N)›⟩
  | 1 =>
    exact ⟨hP, ‹FiniteDimensional ℂ (U2 1 ⟶ N)›⟩
  | 2 =>
    exact ⟨‹FiniteDimensional ℂ (U2 1 ⟶ N)›, ‹FiniteDimensional ℂ (U2 4 ⟶ N)›⟩
  | 3 =>
    exact ⟨hP, ‹FiniteDimensional ℂ (U2 3 ⟶ N)›⟩
  | 4 =>
    exact ⟨hP, ‹FiniteDimensional ℂ (U2 4 ⟶ N)›⟩
  | 5 =>
    exact ⟨‹FiniteDimensional ℂ (U2 1 ⟶ N)›, ‹FiniteDimensional ℂ (ModuleCat.of A2 (U2 3 × U2 4) ⟶ N)›⟩

lemma eulerForm_U2 (k : Fin 6) (N : ModuleCat.{0} A2) [Module.Finite A2 N] :
    eulerForm ℂ (U2 k) N =
      ((dimU2 k 0 : ℤ) + (dimU2 k 2 : ℤ)) * (eigRank (e2 1) N : ℤ) -
      (dimU2 k 0 : ℤ) * (eigRank (e2 0) N : ℤ) -
      (dimU2 k 1 : ℤ) * (eigRank (e2 1) N : ℤ) -
      (dimU2 k 2 : ℤ) * (eigRank (e2 2) N : ℤ) := by
  obtain ⟨hfd1, hfd2⟩ := finDim_resU2 k N
  have hf3 : Module.finrank ℂ (U2 3 ⟶ N) = eigRank (e2 0) N :=
    (homCongrLeft isoP2_0 N).symm.finrank_eq.trans (finrank_hom_idem (e2 0) (e2_idem 0) N)
  have hf1 : Module.finrank ℂ (U2 1 ⟶ N) = eigRank (e2 1) N :=
    (homCongrLeft isoP2_1 N).symm.finrank_eq.trans (finrank_hom_idem (e2 1) (e2_idem 1) N)
  have hf4 : Module.finrank ℂ (U2 4 ⟶ N) = eigRank (e2 2) N :=
    (homCongrLeft isoP2_2 N).symm.finrank_eq.trans (finrank_hom_idem (e2 2) (e2_idem 2) N)
  have hf34 : Module.finrank ℂ (ModuleCat.of A2 (U2 3 × U2 4) ⟶ N) =
      eigRank (e2 0) N + eigRank (e2 2) N := by
    have : FiniteDimensional ℂ (U2 3 ⟶ N) :=
      have := finiteDim_hom_idem (e2 0) (e2_idem 0) N; (homCongrLeft isoP2_0 N).finiteDimensional
    have : FiniteDimensional ℂ (U2 4 ⟶ N) :=
      have := finiteDim_hom_idem (e2 2) (e2_idem 2) N; (homCongrLeft isoP2_2 N).finiteDimensional
    rw [(prodHomEquiv (U2 3) (U2 4) N).finrank_eq, Module.finrank_prod, hf3, hf4]
  have hfp : Module.finrank ℂ (ModuleCat.of A2 PUnit.{1} ⟶ N) = 0 := by
    have : Subsingleton (ModuleCat.of A2 PUnit.{1} ⟶ N) :=
      ⟨fun u v => by apply ModuleCat.hom_ext; ext ⟨⟩; exact (map_zero u.hom).trans (map_zero v.hom).symm⟩
    exact Module.finrank_zero_of_subsingleton
  match k with
  | 0 =>
    rw [(resU2 0).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (U2 1 ⟶ N) : ℤ) - (Module.finrank ℂ (U2 3 ⟶ N) : ℤ) = _
    rw [hf1, hf3]; dsimp [dimU2]; omega
  | 1 =>
    rw [(resU2 1).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (ModuleCat.of A2 PUnit.{1} ⟶ N) : ℤ) - (Module.finrank ℂ (U2 1 ⟶ N) : ℤ) = _
    rw [hfp, hf1]; dsimp [dimU2]; omega
  | 2 =>
    rw [(resU2 2).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (U2 1 ⟶ N) : ℤ) - (Module.finrank ℂ (U2 4 ⟶ N) : ℤ) = _
    rw [hf1, hf4]; dsimp [dimU2]; omega
  | 3 =>
    rw [(resU2 3).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (ModuleCat.of A2 PUnit.{1} ⟶ N) : ℤ) - (Module.finrank ℂ (U2 3 ⟶ N) : ℤ) = _
    rw [hfp, hf3]; dsimp [dimU2]; omega
  | 4 =>
    rw [(resU2 4).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (ModuleCat.of A2 PUnit.{1} ⟶ N) : ℤ) - (Module.finrank ℂ (U2 4 ⟶ N) : ℤ) = _
    rw [hfp, hf4]; dsimp [dimU2]; omega
  | 5 =>
    rw [(resU2 5).eulerForm_eq N hfd1 hfd2]
    change (Module.finrank ℂ (U2 1 ⟶ N) : ℤ) - (Module.finrank ℂ (ModuleCat.of A2 (U2 3 × U2 4) ⟶ N) : ℤ) = _
    rw [hf1, hf34]; dsimp [dimU2]; omega

def S2 : Fin 3 → ModuleCat.{0} A2
  | 0 => U2 0
  | 1 => U2 1
  | 2 => U2 2

lemma finrank_S2 (i : Fin 3) :
    @Module.finrank ℂ (S2 i) _ _ (Module.restrictScalars ℂ A2 (S2 i)) = 1 := by
  have alg : ∀ c : ℂ, (algebraMap ℂ A2 c).1 = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]; rfl
  match i with
  | 0 =>
    let _ : Module ℂ (S2 0) := Module.restrictScalars ℂ A2 (S2 0)
    exact (LinearEquiv.finrank_eq (show (S2 0 : Type) ≃ₗ[ℂ] ℂ from
      { toFun := fun (v : S2 0) => v.v0, invFun := fun c => ⟨c, ⟨⟩, ⟨⟩⟩,
        left_inv := fun ⟨_, ⟨⟩, ⟨⟩⟩ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl,
        map_smul' := fun c v => by
          change (algebraMap ℂ A2 c).1 0 0 * v.v0 = c * v.v0; simp [alg c] })).trans (Module.finrank_self ℂ)
  | 1 =>
    let _ : Module ℂ (S2 1) := Module.restrictScalars ℂ A2 (S2 1)
    exact (LinearEquiv.finrank_eq (show (S2 1 : Type) ≃ₗ[ℂ] ℂ from
      { toFun := fun (v : S2 1) => v.v1, invFun := fun c => ⟨⟨⟩, c, ⟨⟩⟩,
        left_inv := fun ⟨⟨⟩, _, ⟨⟩⟩ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl,
        map_smul' := fun c v => by
          change (algebraMap ℂ A2 c).1 1 0 * 0 + (algebraMap ℂ A2 c).1 1 1 * v.v1 +
            (algebraMap ℂ A2 c).1 1 2 * 0 = c * v.v1; simp [alg c] })).trans (Module.finrank_self ℂ)
  | 2 =>
    let _ : Module ℂ (S2 2) := Module.restrictScalars ℂ A2 (S2 2)
    exact (LinearEquiv.finrank_eq (show (S2 2 : Type) ≃ₗ[ℂ] ℂ from
      { toFun := fun (v : S2 2) => v.v2, invFun := fun c => ⟨⟨⟩, ⟨⟩, c⟩,
        left_inv := fun ⟨⟨⟩, ⟨⟩, _⟩ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl,
        map_smul' := fun c v => by
          change (algebraMap ℂ A2 c).1 2 2 * v.v2 = c * v.v2; simp [alg c] })).trans (Module.finrank_self ℂ)

lemma a2_simples : IsCompleteSimpleFamily A2 3 S2 := by
  refine ⟨fun i => isSimple_of_finrank_one (S2 i) (finrank_S2 i), fun i j ⟨eij⟩ => ?_, fun L hL => ?_⟩
  · by_contra hij
    match i, j, hij, eij with
    | 0, 0, hij, _ | 1, 1, hij, _ | 2, 2, hij, _ => exact hij rfl
    | 0, 1, _, eij | 0, 2, _, eij | 1, 0, _, eij | 1, 2, _, eij | 2, 0, _, eij | 2, 1, _, eij =>
      have h0 := (eigRank_U2 _ 0).symm.trans ((eig_iso_finrank (e2 0) eij).trans (eigRank_U2 _ 0))
      have h1 := (eigRank_U2 _ 1).symm.trans ((eig_iso_finrank (e2 1) eij).trans (eigRank_U2 _ 1))
      dsimp [dimU2] at h0 h1; omega
  · obtain ⟨k, ⟨ek⟩⟩ := a2_classify_indec L (isIndec_of_isSimple L hL)
    have := hL; have hUk : IsSimpleModule A2 (U2 k) := IsSimpleModule.congr ek.toLinearEquiv.symm
    match k, ek, hUk with
    | 0, ek, hUk =>
      exact ⟨0, ⟨ek⟩⟩
    | 1, ek, hUk =>
      exact ⟨1, ⟨ek⟩⟩
    | 2, ek, hUk =>
      exact ⟨2, ⟨ek⟩⟩
    | 3, ek, hUk =>
      exfalso; refine not_isSimple_of_proper_submod (LinearMap.range (resU2 0).f.hom) ?_ ?_ hUk
      · intro h; exact one_ne_zero (congrArg Triple.v1
          ((Submodule.eq_bot_iff _).mp h _ ⟨(⟨⟨⟩, 1, ⟨⟩⟩ : U2 1), rfl⟩))
      · intro h; obtain ⟨_, hu⟩ := LinearMap.range_eq_top.mp h ⟨1, 0, ⟨⟩⟩
        exact zero_ne_one (congrArg Triple.v0 hu)
    | 4, ek, hUk =>
      exfalso; refine not_isSimple_of_proper_submod (LinearMap.range (resU2 2).f.hom) ?_ ?_ hUk
      · intro h; exact one_ne_zero (congrArg Triple.v1
          ((Submodule.eq_bot_iff _).mp h _ ⟨(⟨⟨⟩, 1, ⟨⟩⟩ : U2 1), rfl⟩))
      · intro h; obtain ⟨_, hu⟩ := LinearMap.range_eq_top.mp h ⟨⟨⟩, 0, 1⟩
        exact zero_ne_one (congrArg Triple.v2 hu)
    | 5, ek, hUk =>
      exfalso
      let sub5 : Submodule A2 (U2 5) :=
        { carrier := {v | v.v0 = 0 ∧ v.v2 = 0}, zero_mem' := ⟨rfl, rfl⟩,
          add_mem' := fun ha hb => ⟨by change _ + _ = 0; rw [ha.1, hb.1, add_zero],
            by change _ + _ = 0; rw [ha.2, hb.2, add_zero]⟩,
          smul_mem' := fun m v hv => ⟨by change m.1 0 0 * v.v0 = 0; rw [hv.1, mul_zero],
            by change m.1 2 2 * v.v2 = 0; rw [hv.2, mul_zero]⟩ }
      refine not_isSimple_of_proper_submod sub5 ?_ ?_ hUk
      · intro h; exact one_ne_zero (congrArg Triple.v1
          ((Submodule.eq_bot_iff sub5).mp h (⟨0, 1, 0⟩ : U2 5) ⟨rfl, rfl⟩))
      · intro h; exact one_ne_zero (Submodule.eq_top_iff'.mp h (⟨1, 0, 0⟩ : U2 5)).1

lemma finrank_ext1_S2 (i j : Fin 3) :
    Module.finrank ℂ (Ext (S2 i) (S2 j) 1) =
      if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
  have : ∀ k, Module.Finite A2 (U2 k) := finite_U2
  have hhom : Module.finrank ℂ (S2 i ⟶ S2 j) = if i = j then 1 else 0 := by
    rw [finrank_hom_simple (S2 i) (S2 j) (finrank_S2 i) (finrank_S2 j) (a2_simples.1 i) (a2_simples.1 j)]
    have : Nonempty (S2 i ≅ S2 j) ↔ i = j := ⟨a2_simples.2.1 i j, fun h => h ▸ ⟨Iso.refl _⟩⟩
    simp [this]
  have heu : eulerForm ℂ (S2 i) (S2 j) =
      (Module.finrank ℂ (Ext (S2 i) (S2 j) 1) : ℤ) - (Module.finrank ℂ (S2 i ⟶ S2 j) : ℤ) := rfl
  match i, j, hhom, heu with
  | 0, 0, hhom, heu | 0, 1, hhom, heu | 0, 2, hhom, heu
  | 1, 0, hhom, heu | 1, 1, hhom, heu | 1, 2, hhom, heu
  | 2, 0, hhom, heu | 2, 1, hhom, heu | 2, 2, hhom, heu =>
    dsimp [S2] at heu hhom ⊢
    rw [eulerForm_U2, eigRank_U2, eigRank_U2, eigRank_U2] at heu
    dsimp [dimU2] at heu
    omega

lemma same_underlying_quiver : HasSameUnderlyingQuiver ℂ A1 A2 :=
  ⟨3, S1, S2, a1_simples, a2_simples,
    fun i => by fin_cases i <;> simp [finrank_ext1_S1, finrank_ext1_S2],
    fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
        simp [finrank_ext1_S1, finrank_ext1_S2]⟩

lemma indec_U2 (k : Fin 6) : IsIndecomposableMod (U2 k) := by
  have idemC : ∀ c : ℂ, c * c = c → c = 0 ∨ c = 1 := fun c hc => by
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  match k with
  | 0 =>
    have : Nontrivial (U2 0) := ⟨⟨1, ⟨⟩, ⟨⟩⟩, 0, fun h => one_ne_zero (congrArg Triple.v0 h)⟩
    refine indec_of_only_trivial_idemp (U2 0) fun f hf => ?_
    let u : U2 0 := ⟨1, ⟨⟩, ⟨⟩⟩
    let c : ℂ := (f u).v0
    have hfc : ∀ x : U2 0, f x = ⟨c * x.v0, ⟨⟩, ⟨⟩⟩ := fun ⟨a, ⟨⟩, ⟨⟩⟩ => Triple.ext (by
      have h := congrArg Triple.v0 (map_smul f (mkA2 a 0 0 0 0) u)
      have hu : mkA2 a 0 0 0 0 • u = ⟨a, ⟨⟩, ⟨⟩⟩ := Triple.ext (mul_one a) rfl rfl
      rw [hu] at h; exact h.trans (mul_comm a c)) rfl rfl
    have hcc : c * c = c := by
      have h : (f (f u)).v0 = (f u).v0 := congrArg Triple.v0 (DFunLike.congr_fun hf u)
      rw [hfc (f u), hfc u] at h
      change c * (c * 1) = c * 1 at h; simpa only [mul_one] using h
    rcases idemC c hcc with hc | hc
    · left; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext (zero_mul _) rfl rfl)
    · right; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext (one_mul _) rfl rfl)
  | 1 =>
    have : Nontrivial (U2 1) := ⟨⟨⟨⟩, 1, ⟨⟩⟩, 0, fun h => one_ne_zero (congrArg Triple.v1 h)⟩
    refine indec_of_only_trivial_idemp (U2 1) fun f hf => ?_
    let u : U2 1 := ⟨⟨⟩, 1, ⟨⟩⟩
    let c : ℂ := (f u).v1
    have hfc : ∀ x : U2 1, f x = ⟨⟨⟩, c * x.v1, ⟨⟩⟩ := fun ⟨⟨⟩, a, ⟨⟩⟩ => Triple.ext rfl (by
      have h := congrArg Triple.v1 (map_smul f (mkA2 0 0 a 0 0) u)
      have hu : mkA2 0 0 a 0 0 • u = ⟨⟨⟩, a, ⟨⟩⟩ :=
        Triple.ext rfl (show (0 : ℂ) * 0 + a * 1 + 0 * 0 = a by ring) rfl
      rw [hu] at h
      exact (h.trans (show (0 : ℂ) * 0 + a * c + 0 * 0 = a * c by ring)).trans (mul_comm a c)) rfl
    have hcc : c * c = c := by
      have h : (f (f u)).v1 = (f u).v1 := congrArg Triple.v1 (DFunLike.congr_fun hf u)
      rw [hfc (f u), hfc u] at h
      change c * (c * 1) = c * 1 at h; simpa only [mul_one] using h
    rcases idemC c hcc with hc | hc
    · left; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext rfl (zero_mul _) rfl)
    · right; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext rfl (one_mul _) rfl)
  | 2 =>
    have : Nontrivial (U2 2) := ⟨⟨⟨⟩, ⟨⟩, 1⟩, 0, fun h => one_ne_zero (congrArg Triple.v2 h)⟩
    refine indec_of_only_trivial_idemp (U2 2) fun f hf => ?_
    let u : U2 2 := ⟨⟨⟩, ⟨⟩, 1⟩
    let c : ℂ := (f u).v2
    have hfc : ∀ x : U2 2, f x = ⟨⟨⟩, ⟨⟩, c * x.v2⟩ := fun ⟨⟨⟩, ⟨⟩, a⟩ => Triple.ext rfl rfl (by
      have h := congrArg Triple.v2 (map_smul f (mkA2 0 0 0 0 a) u)
      have hu : mkA2 0 0 0 0 a • u = ⟨⟨⟩, ⟨⟩, a⟩ := Triple.ext rfl rfl (mul_one a)
      rw [hu] at h; exact h.trans (mul_comm a c))
    have hcc : c * c = c := by
      have h : (f (f u)).v2 = (f u).v2 := congrArg Triple.v2 (DFunLike.congr_fun hf u)
      rw [hfc (f u), hfc u] at h
      change c * (c * 1) = c * 1 at h; simpa only [mul_one] using h
    rcases idemC c hcc with hc | hc
    · left; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext rfl rfl (zero_mul _))
    · right; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext rfl rfl (one_mul _))
  | 3 =>
    have : Nontrivial (U2 3) := ⟨⟨1, 0, ⟨⟩⟩, 0, fun h => one_ne_zero (congrArg Triple.v0 h)⟩
    refine indec_of_only_trivial_idemp (U2 3) fun f hf => ?_
    let u : U2 3 := ⟨1, 0, ⟨⟩⟩
    let c : ℂ := (f u).v0
    have hu1 : (f u).v1 = 0 := by
      have h := congrArg Triple.v1 (map_smul f (e2 0) u)
      rw [show e2 0 • u = u from Triple.ext (one_mul 1)
        (show (0 : ℂ) * 1 + 0 * 0 + 0 * 0 = 0 by ring) rfl] at h
      exact h.trans (show (0 : ℂ) * _ + 0 * _ + 0 * 0 = 0 by ring)
    have hfc : ∀ x : U2 3, f x = ⟨c * x.v0, c * x.v1, ⟨⟩⟩ := fun ⟨a0, a1, ⟨⟩⟩ => by
      have h := map_smul f (mkA2 a0 a1 0 0 0) u
      rw [show mkA2 a0 a1 0 0 0 • u = ⟨a0, a1, ⟨⟩⟩ from
        Triple.ext (mul_one a0) (show a1 * 1 + 0 * 0 + 0 * 0 = a1 by ring) rfl] at h
      exact h.trans (Triple.ext (mul_comm a0 c)
        (by change a1 * c + 0 * (f u).v1 + 0 * 0 = c * a1; rw [hu1]; ring) rfl)
    have hcc : c * c = c := by
      have h : (f (f u)).v0 = (f u).v0 := congrArg Triple.v0 (DFunLike.congr_fun hf u)
      rw [hfc (f u), hfc u] at h; simpa [u] using h
    rcases idemC c hcc with hc | hc
    · left; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext (zero_mul _) (zero_mul _) rfl)
    · right; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext (one_mul _) (one_mul _) rfl)
  | 4 =>
    have : Nontrivial (U2 4) := ⟨⟨⟨⟩, 0, 1⟩, 0, fun h => one_ne_zero (congrArg Triple.v2 h)⟩
    refine indec_of_only_trivial_idemp (U2 4) fun f hf => ?_
    let u : U2 4 := ⟨⟨⟩, 0, 1⟩
    let c : ℂ := (f u).v2
    have hu1 : (f u).v1 = 0 := by
      have h := congrArg Triple.v1 (map_smul f (e2 2) u)
      rw [show e2 2 • u = u from Triple.ext rfl
        (show (0 : ℂ) * 0 + 0 * 0 + 0 * 1 = 0 by ring) (one_mul 1)] at h
      exact h.trans (show (0 : ℂ) * 0 + 0 * _ + 0 * _ = 0 by ring)
    have hfc : ∀ x : U2 4, f x = ⟨⟨⟩, c * x.v1, c * x.v2⟩ := fun ⟨⟨⟩, a1, a2⟩ => by
      have h := map_smul f (mkA2 0 0 0 a1 a2) u
      rw [show mkA2 0 0 0 a1 a2 • u = ⟨⟨⟩, a1, a2⟩ from
        Triple.ext rfl (show (0 : ℂ) * 0 + 0 * 0 + a1 * 1 = a1 by ring) (mul_one a2)] at h
      exact h.trans (Triple.ext rfl
        (by change (0 : ℂ) * 0 + 0 * (f u).v1 + a1 * c = c * a1; rw [hu1]; ring) (mul_comm a2 c))
    have hcc : c * c = c := by
      have h : (f (f u)).v2 = (f u).v2 := congrArg Triple.v2 (DFunLike.congr_fun hf u)
      rw [hfc (f u), hfc u] at h; simpa [u] using h
    rcases idemC c hcc with hc | hc
    · left; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext rfl (zero_mul _) (zero_mul _))
    · right; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext rfl (one_mul _) (one_mul _))
  | 5 =>
    have : Nontrivial (U2 5) := ⟨⟨0, 1, 0⟩, 0, fun h => one_ne_zero (congrArg Triple.v1 h)⟩
    refine indec_of_only_trivial_idemp (U2 5) fun f hf => ?_
    let u0 : U2 5 := ⟨1, 0, 0⟩; let u1 : U2 5 := ⟨0, 1, 0⟩; let u2 : U2 5 := ⟨0, 0, 1⟩
    let c : ℂ := (f u1).v1
    have h1 : f u1 = ⟨0, c, 0⟩ := by
      have h := map_smul f (e2 1) u1
      rw [show e2 1 • u1 = u1 from Triple.ext (zero_mul 0)
        (show (0 : ℂ) * 0 + 1 * 1 + 0 * 0 = 1 by ring) (zero_mul 0)] at h
      exact h.trans (Triple.ext (zero_mul _)
        (show (0 : ℂ) * _ + 1 * c + 0 * _ = c by ring) (zero_mul _))
    have h0 : f u0 = ⟨c, 0, 0⟩ := by
      have he := map_smul f (e2 0) u0
      rw [show e2 0 • u0 = u0 from Triple.ext (one_mul 1)
        (show (0 : ℂ) * 1 + 0 * 0 + 0 * 0 = 0 by ring) (zero_mul 0)] at he
      have ha := congrArg Triple.v1 (map_smul f α2_10 u0)
      rw [show α2_10 • u0 = u1 from Triple.ext (zero_mul 1)
        (show (1 : ℂ) * 1 + 0 * 0 + 0 * 0 = 1 by ring) (zero_mul 0), h1] at ha
      have hc0 : (f u0).v0 = c :=
        (ha.trans (show (1 : ℂ) * (f u0).v0 + 0 * _ + 0 * _ = (f u0).v0 by ring)).symm
      exact he.trans (Triple.ext ((one_mul _).trans hc0)
        (show (0 : ℂ) * _ + 0 * _ + 0 * _ = 0 by ring) (zero_mul _))
    have h2 : f u2 = ⟨0, 0, c⟩ := by
      have he := map_smul f (e2 2) u2
      rw [show e2 2 • u2 = u2 from Triple.ext (zero_mul 0)
        (show (0 : ℂ) * 0 + 0 * 0 + 0 * 1 = 0 by ring) (one_mul 1)] at he
      have ha := congrArg Triple.v1 (map_smul f α2_12 u2)
      rw [show α2_12 • u2 = u1 from Triple.ext (zero_mul 0)
        (show (0 : ℂ) * 0 + 0 * 0 + 1 * 1 = 1 by ring) (zero_mul 1), h1] at ha
      have hc2 : (f u2).v2 = c :=
        (ha.trans (show (0 : ℂ) * _ + 0 * _ + 1 * (f u2).v2 = (f u2).v2 by ring)).symm
      exact he.trans (Triple.ext (zero_mul _)
        (show (0 : ℂ) * _ + 0 * _ + 0 * _ = 0 by ring) ((one_mul _).trans hc2))
    have hfc : ∀ x : U2 5, f x = ⟨c * x.v0, c * x.v1, c * x.v2⟩ := fun ⟨a0, a1, a2⟩ => by
      have hdec : (⟨a0, a1, a2⟩ : U2 5) =
          mkA2 a0 0 0 0 0 • u0 + mkA2 0 0 a1 0 0 • u1 + mkA2 0 0 0 0 a2 • u2 :=
        Triple.ext (show a0 = a0 * 1 + 0 * 0 + 0 * 0 by ring)
          (show a1 = (0 * 1 + 0 * 0 + 0 * 0) + (0 * 0 + a1 * 1 + 0 * 0) + (0 * 0 + 0 * 0 + 0 * 1) by ring)
          (show a2 = 0 * 0 + 0 * 0 + a2 * 1 by ring)
      conv_lhs => rw [hdec, map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]
      exact Triple.ext (show a0 * c + 0 * 0 + 0 * 0 = c * a0 by ring)
        (show (0 * c + 0 * 0 + 0 * 0) + (0 * 0 + a1 * c + 0 * 0) + (0 * 0 + 0 * 0 + 0 * c) =
          c * a1 by ring)
        (show 0 * 0 + 0 * 0 + a2 * c = c * a2 by ring)
    have hcc : c * c = c := by
      have h : (f (f u1)).v1 = (f u1).v1 := congrArg Triple.v1 (DFunLike.congr_fun hf u1)
      rw [hfc (f u1), hfc u1] at h; simpa [u1] using h
    rcases idemC c hcc with hc | hc
    · left; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext (zero_mul _) (zero_mul _) (zero_mul _))
    · right; ext x; exact (hfc x).trans (by rw [hc]; exact Triple.ext (one_mul _) (one_mul _) (one_mul _))

def regSummand : Fin 3 → ModuleCat.{0} A2
  | 0 => U2 3
  | 1 => U2 1
  | 2 => U2 4

def T_reg : ModuleCat.{0} A2 := ModuleCat.of A2 (∀ i : Fin 3, regSummand i)

def isoA2Reg : ModuleCat.of A2 A2 ≅ T_reg :=
  LinearEquiv.toModuleIso
    { toFun := fun a i =>
        match i with
        | 0 => ⟨a.1 0 0, a.1 1 0, ⟨⟩⟩
        | 1 => ⟨⟨⟩, a.1 1 1, ⟨⟩⟩
        | 2 => ⟨⟨⟩, a.1 1 2, a.1 2 2⟩
      invFun := fun f => mkA2 (f 0).v0 (f 0).v1 (f 1).v1 (f 2).v1 (f 2).v2
      left_inv := fun ⟨a, a1, a2, a3, a4⟩ => by
        apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [mkA2, a1, a2, a3, a4]
      right_inv := fun f => funext fun i => by fin_cases i <;> exact Triple.ext rfl rfl rfl
      map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl
      map_smul' := fun m a => funext fun i => by
        fin_cases i
        · exact Triple.ext
            (by change (m.1 * a.1) 0 0 = m.1 0 0 * a.1 0 0
                simp [Matrix.mul_apply, Fin.sum_univ_three, m.2.1, m.2.2.1])
            (by change (m.1 * a.1) 1 0 = m.1 1 0 * a.1 0 0 + m.1 1 1 * a.1 1 0 + m.1 1 2 * 0
                simp [Matrix.mul_apply, Fin.sum_univ_three, a.2.2.2.1]) rfl
        · exact Triple.ext rfl
            (by change (m.1 * a.1) 1 1 = m.1 1 0 * 0 + m.1 1 1 * a.1 1 1 + m.1 1 2 * 0
                simp [Matrix.mul_apply, Fin.sum_univ_three, a.2.1, a.2.2.2.2]) rfl
        · exact Triple.ext rfl
            (by change (m.1 * a.1) 1 2 = m.1 1 0 * 0 + m.1 1 1 * a.1 1 2 + m.1 1 2 * a.1 2 2
                simp [Matrix.mul_apply, Fin.sum_univ_three, a.2.2.1])
            (by change (m.1 * a.1) 2 2 = m.1 2 2 * a.1 2 2
                simp [Matrix.mul_apply, Fin.sum_univ_three, m.2.2.2.1, m.2.2.2.2]) }

lemma T_reg_basicTilting : IsBasicTiltingMod T_reg := by
  have : ∀ i, Module.Finite A2 (regSummand i) := fun i => by fin_cases i <;> exact finite_U2 _
  have hfinR : Module.Finite A2 T_reg :=
    show Module.Finite A2 (∀ i : Fin 3, regSummand i) from inferInstance
  let resR : ∀ i, ProjRes A2 (regSummand i) := fun i =>
    match i with | 0 => resU2 3 | 1 => resU2 1 | 2 => resU2 4
  refine ⟨hfinR,
    ⟨3, regSummand, fun i => by fin_cases i <;> exact indec_U2 _, fun i j ⟨eij⟩ => ?_, ⟨Iso.refl _⟩⟩,
    (ProjRes.pi resR).hasProjDimLE1,
    ext1_pi_subsingleton resR regSummand (fun i _ u => ⟨0, by
      match i, u with
      | 0, u | 1, u | 2, u => apply ModuleCat.hom_ext; ext ⟨⟩; exact (map_zero u.hom).symm⟩),
    ⟨ShortComplex.mk (𝟙 T_reg) (ModuleCat.ofHom (0 : (T_reg : Type) →ₗ[A2] PUnit.{1}))
        (by apply ModuleCat.hom_ext; ext),
      ModuleCat.shortComplex_shortExact _ (fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩)
        Function.injective_id (fun ⟨⟩ => ⟨0, rfl⟩),
      ⟨isoA2Reg.symm⟩,
      ⟨1, ModuleCat.of A2 PUnit.{1}, ⟨LinearEquiv.toModuleIso
        { toFun := fun p _ => p.1, invFun := fun f => (f 0, ⟨⟩),
          left_inv := fun ⟨_, ⟨⟩⟩ => rfl,
          right_inv := fun _ => funext fun i => by fin_cases i; rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩⟩,
      ⟨0, ModuleCat.of A2 PUnit.{1}, ⟨LinearEquiv.toModuleIso
        { toFun := fun _ i => i.elim0, invFun := fun _ => (⟨⟩, ⟨⟩),
          left_inv := fun ⟨⟨⟩, ⟨⟩⟩ => rfl, right_inv := fun _ => funext fun i => i.elim0,
          map_add' := fun _ _ => funext fun i => i.elim0,
          map_smul' := fun _ _ => funext fun i => i.elim0 }⟩⟩⟩⟩
  by_contra hij
  match i, j, hij, eij with
  | 0, 0, hij, _ | 1, 1, hij, _ | 2, 2, hij, _ => exact hij rfl
  | 0, 1, _, eij | 0, 2, _, eij | 1, 0, _, eij | 1, 2, _, eij | 2, 0, _, eij | 2, 1, _, eij =>
    have h0 := (eigRank_U2 _ 0).symm.trans ((eig_iso_finrank (e2 0) eij).trans (eigRank_U2 _ 0))
    have h2 := (eigRank_U2 _ 2).symm.trans ((eig_iso_finrank (e2 2) eij).trans (eigRank_U2 _ 2))
    dsimp [dimU2] at h0 h2; omega

def sliceSummand : Fin 3 → ModuleCat.{0} A2
  | 0 => U2 0
  | 1 => U2 2
  | 2 => U2 5

def T_slice : ModuleCat.{0} A2 := ModuleCat.of A2 (∀ i : Fin 3, sliceSummand i)

lemma T_slice_basic : IsBasicMod T_slice := by
  refine ⟨3, sliceSummand, fun i => by fin_cases i <;> exact indec_U2 _,
    fun i j ⟨eij⟩ => ?_, ⟨Iso.refl _⟩⟩
  by_contra hij
  match i, j, hij, eij with
  | 0, 0, hij, _ | 1, 1, hij, _ | 2, 2, hij, _ => exact hij rfl
  | 0, 1, _, eij | 0, 2, _, eij | 1, 0, _, eij | 1, 2, _, eij | 2, 0, _, eij | 2, 1, _, eij =>
    have h0 := (eigRank_U2 _ 0).symm.trans ((eig_iso_finrank (e2 0) eij).trans (eigRank_U2 _ 0))
    have h2 := (eigRank_U2 _ 2).symm.trans ((eig_iso_finrank (e2 2) eij).trans (eigRank_U2 _ 2))
    dsimp [dimU2] at h0 h2; omega

lemma T_slice_inAdd_X2 : InAdd T_slice (ModuleCat.of A2 (Fin 3 → (U2 5 : Type))) :=
  ⟨3, ModuleCat.of A2 (Fin 3 → (U2 0 : Type) × (U2 2 : Type)), ⟨LinearEquiv.toModuleIso
    { toFun := fun p k i => match i with | 0 => (p.2 k).1 | 1 => (p.2 k).2 | 2 => p.1 k
      invFun := fun f => (fun k => f k 2, fun k => (f k 0, f k 1))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => funext fun _ => funext fun i => match i with | 0 | 1 | 2 => rfl
      map_add' := fun _ _ => funext fun _ => funext fun i => match i with | 0 | 1 | 2 => rfl
      map_smul' := fun _ _ => funext fun _ => funext fun i => match i with | 0 | 1 | 2 => rfl }⟩⟩

lemma T_slice_inAdd_X3 :
    InAdd T_slice (ModuleCat.of A2 (Fin 2 → (U2 0 : Type) × (U2 2 : Type))) :=
  ⟨2, ModuleCat.of A2 (Fin 2 → (U2 5 : Type)), ⟨LinearEquiv.toModuleIso
    { toFun := fun p k i => match i with | 0 => (p.1 k).1 | 1 => (p.1 k).2 | 2 => p.2 k
      invFun := fun f => (fun k => (f k 0, f k 1), fun k => f k 2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => funext fun _ => funext fun i => match i with | 0 | 1 | 2 => rfl
      map_add' := fun _ _ => funext fun _ => funext fun i => match i with | 0 | 1 | 2 => rfl
      map_smul' := fun _ _ => funext fun _ => funext fun i => match i with | 0 | 1 | 2 => rfl }⟩⟩

lemma T_slice_coresolution :
    ∃ S : ShortComplex (ModuleCat.{0} A2), S.ShortExact ∧
      Nonempty (S.X₁ ≅ ModuleCat.of A2 A2) ∧ InAdd T_slice S.X₂ ∧ InAdd T_slice S.X₃ := by
  let X2 : ModuleCat.{0} A2 := ModuleCat.of A2 (Fin 3 → (U2 5 : Type))
  let X3 : ModuleCat.{0} A2 := ModuleCat.of A2 (Fin 2 → (U2 0 : Type) × (U2 2 : Type))
  let ι : T_reg ⟶ X2 := ModuleCat.ofHom (R := A2) (X := T_reg) (Y := X2)
    { toFun := fun p i =>
        match i with
        | 0 => ⟨(p 0).v0, (p 0).v1, 0⟩
        | 1 => ⟨0, (p 1).v1, 0⟩
        | 2 => ⟨0, (p 2).v1, (p 2).v2⟩
      map_add' := fun _ _ => funext fun i =>
        match i with
        | 0 => Triple.ext rfl rfl (add_zero 0).symm
        | 1 => Triple.ext (add_zero 0).symm rfl (add_zero 0).symm
        | 2 => Triple.ext (add_zero 0).symm rfl rfl
      map_smul' := fun m p => funext fun i =>
        match i with
        | 0 => Triple.ext rfl rfl (mul_zero _).symm
        | 1 => Triple.ext (mul_zero _).symm rfl (mul_zero _).symm
        | 2 => Triple.ext (mul_zero _).symm rfl rfl }
  let π : X2 ⟶ X3 := ModuleCat.ofHom (R := A2) (X := X2) (Y := X3)
    { toFun := fun q j =>
        match j with
        | 0 => (⟨(q 1).v0, ⟨⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩, (q 0).v2⟩)
        | 1 => (⟨(q 2).v0, ⟨⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩, (q 1).v2⟩)
      map_add' := fun _ _ => funext fun j => match j with | 0 | 1 => rfl
      map_smul' := fun _ _ => funext fun j => match j with | 0 | 1 => rfl }
  let S : ShortComplex (ModuleCat.{0} A2) := ShortComplex.mk ι π
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro p; funext j; match j with | 0 | 1 => rfl)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (fun q =>
      ⟨fun hq => by
        have h0 : π.hom q 0 = 0 := congrFun hq 0
        have h1 : π.hom q 1 = 0 := congrFun hq 1
        refine ⟨fun i =>
          match i with
          | 0 => ⟨(q 0).v0, (q 0).v1, ⟨⟩⟩
          | 1 => ⟨⟨⟩, (q 1).v1, ⟨⟩⟩
          | 2 => ⟨⟨⟩, (q 2).v1, (q 2).v2⟩, funext fun i => ?_⟩
        match i with
        | 0 =>
          exact Triple.ext rfl rfl
            (congrArg (fun z : (U2 0 : Type) × (U2 2 : Type) => z.2.v2) h0).symm
        | 1 =>
          exact Triple.ext
            (congrArg (fun z : (U2 0 : Type) × (U2 2 : Type) => z.1.v0) h0).symm rfl
            (congrArg (fun z : (U2 0 : Type) × (U2 2 : Type) => z.2.v2) h1).symm
        | 2 =>
          exact Triple.ext
            (congrArg (fun z : (U2 0 : Type) × (U2 2 : Type) => z.1.v0) h1).symm rfl rfl,
      fun ⟨_, hp⟩ => by rw [← hp]; funext j; match j with | 0 | 1 => rfl⟩)
    (fun p₁ p₂ h => funext fun i => by
      have h0 : ι.hom p₁ 0 = ι.hom p₂ 0 := congrFun h 0
      have h1 : ι.hom p₁ 1 = ι.hom p₂ 1 := congrFun h 1
      have h2 : ι.hom p₁ 2 = ι.hom p₂ 2 := congrFun h 2
      match i with
      | 0 =>
        exact Triple.ext (congrArg (fun z : U2 5 => z.v0) h0)
          (congrArg (fun z : U2 5 => z.v1) h0) rfl
      | 1 =>
        exact Triple.ext rfl (congrArg (fun z : U2 5 => z.v1) h1) rfl
      | 2 =>
        exact Triple.ext rfl (congrArg (fun z : U2 5 => z.v1) h2)
          (congrArg (fun z : U2 5 => z.v2) h2))
    (fun r => ⟨fun i =>
        match i with
        | 0 => ⟨0, 0, (r 0).2.v2⟩
        | 1 => ⟨(r 0).1.v0, 0, (r 1).2.v2⟩
        | 2 => ⟨(r 1).1.v0, 0, 0⟩, funext fun j => match j with | 0 | 1 => rfl⟩)
  exact ⟨S, hS, ⟨isoA2Reg.symm⟩, T_slice_inAdd_X2, T_slice_inAdd_X3⟩

lemma T_slice_basicTilting : IsBasicTiltingMod T_slice := by
  have : ∀ i, Module.Finite A2 (sliceSummand i) := fun i => by fin_cases i <;> exact finite_U2 _
  have hfinS : Module.Finite A2 T_slice :=
    show Module.Finite A2 (∀ i : Fin 3, sliceSummand i) from inferInstance
  let resS : ∀ i, ProjRes A2 (sliceSummand i) := fun i =>
    match i with | 0 => resU2 0 | 1 => resU2 2 | 2 => resU2 5
  have hkill0 : ∀ w : U2 1 ⟶ U2 0, w = 0 := fun w => by
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨⟩, c, ⟨⟩⟩
    let xc : U2 1 := ⟨⟨⟩, c, ⟨⟩⟩
    have h := congrArg Triple.v0 (map_smul w.hom (e2 1) xc)
    rw [show e2 1 • xc = xc from
      Triple.ext rfl (show (0 : ℂ) * 0 + 1 * c + 0 * 0 = c by ring) rfl] at h
    exact Triple.ext (h.trans (zero_mul _)) rfl rfl
  have hkill2 : ∀ w : U2 1 ⟶ U2 2, w = 0 := fun w => by
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟨⟩, c, ⟨⟩⟩
    let xc : U2 1 := ⟨⟨⟩, c, ⟨⟩⟩
    have h := congrArg Triple.v2 (map_smul w.hom (e2 1) xc)
    rw [show e2 1 • xc = xc from
      Triple.ext rfl (show (0 : ℂ) * 0 + 1 * c + 0 * 0 = c by ring) rfl] at h
    exact Triple.ext rfl rfl (h.trans (zero_mul _))
  have hu5 : ∀ w : U2 1 ⟶ U2 5, ∃ c : ℂ, ∀ x : U2 1, w.hom x = ⟨0, c * x.v1, 0⟩ := fun w => by
    let u1 : U2 1 := ⟨⟨⟩, 1, ⟨⟩⟩
    refine ⟨(w.hom u1).v1, fun ⟨⟨⟩, a, ⟨⟩⟩ => ?_⟩
    have h := map_smul w.hom (mkA2 0 0 a 0 0) u1
    rw [show mkA2 0 0 a 0 0 • u1 = ⟨⟨⟩, a, ⟨⟩⟩ from
      Triple.ext rfl (show (0 : ℂ) * 0 + a * 1 + 0 * 0 = a by ring) rfl] at h
    exact h.trans (Triple.ext (zero_mul _)
      (show (0 : ℂ) * _ + a * _ + 0 * _ = _ * a by ring) (zero_mul _))
  let lift3 : ℂ → (U2 3 ⟶ U2 5) := fun c => ModuleCat.ofHom (R := A2) (X := U2 3) (Y := U2 5)
    { toFun := fun v => ⟨c * v.v0, c * v.v1, 0⟩
      map_add' := fun _ _ => Triple.ext (mul_add _ _ _) (mul_add _ _ _) (add_zero 0).symm
      map_smul' := fun m v => Triple.ext
        (show c * (m.1 0 0 * v.v0) = m.1 0 0 * (c * v.v0) by ring)
        (show c * (m.1 1 0 * v.v0 + m.1 1 1 * v.v1 + m.1 1 2 * 0) =
          m.1 1 0 * (c * v.v0) + m.1 1 1 * (c * v.v1) + m.1 1 2 * 0 by ring)
        (mul_zero _).symm }
  let lift4 : ℂ → (U2 4 ⟶ U2 5) := fun c => ModuleCat.ofHom (R := A2) (X := U2 4) (Y := U2 5)
    { toFun := fun v => ⟨0, c * v.v1, c * v.v2⟩
      map_add' := fun _ _ => Triple.ext (add_zero 0).symm (mul_add _ _ _) (mul_add _ _ _)
      map_smul' := fun m v => Triple.ext (mul_zero _).symm
        (show c * (m.1 1 0 * 0 + m.1 1 1 * v.v1 + m.1 1 2 * v.v2) =
          m.1 1 0 * 0 + m.1 1 1 * (c * v.v1) + m.1 1 2 * (c * v.v2) by ring)
        (show c * (m.1 2 2 * v.v2) = m.1 2 2 * (c * v.v2) by ring) }
  have hrigid : Subsingleton (Ext T_slice T_slice 1) :=
    ext1_pi_subsingleton resS sliceSummand fun i j u => by
      match i, j, u with
      | 0, 0, u | 1, 0, u | 2, 0, u => exact ⟨0, (hkill0 u).symm ▸ rfl⟩
      | 0, 1, u | 1, 1, u | 2, 1, u => exact ⟨0, (hkill2 u).symm ▸ rfl⟩
      | 0, 2, u =>
        obtain ⟨c, hc⟩ := hu5 u; refine ⟨lift3 c, ?_⟩
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact (show (⟨c * 0, c * x.v1, 0⟩ : U2 5) = ⟨0, c * x.v1, 0⟩ from
          Triple.ext (mul_zero c) rfl rfl).trans (hc x).symm
      | 1, 2, u =>
        obtain ⟨c, hc⟩ := hu5 u; refine ⟨lift4 c, ?_⟩
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact (show (⟨0, c * x.v1, c * 0⟩ : U2 5) = ⟨0, c * x.v1, 0⟩ from
          Triple.ext rfl rfl (mul_zero c)).trans (hc x).symm
      | 2, 2, u =>
        obtain ⟨c, hc⟩ := hu5 u
        refine ⟨ModuleCat.ofHom (R := A2) (X := ModuleCat.of A2 ((U2 3 : Type) × (U2 4 : Type)))
          (Y := U2 5) ((lift3 c).hom.coprod 0), ?_⟩
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        change (lift3 c).hom ⟨0, x.v1, ⟨⟩⟩ + 0 = u.hom x
        rw [add_zero]
        exact (show (⟨c * 0, c * x.v1, 0⟩ : U2 5) = ⟨0, c * x.v1, 0⟩ from
          Triple.ext (mul_zero c) rfl rfl).trans (hc x).symm
  exact ⟨hfinS, T_slice_basic, (ProjRes.pi resS).hasProjDimLE1, hrigid, T_slice_coresolution⟩

lemma eulerForm_slice_reg : eulerForm ℂ T_slice T_reg = 5 := by
  have : ∀ k, Module.Finite A2 (U2 k) := finite_U2
  have : ∀ j, Module.Finite A2 (regSummand j) := fun j => match j with | 0 | 1 | 2 => finite_U2 _
  have : Module.Finite A2 T_reg :=
    show Module.Finite A2 (∀ j : Fin 3, regSummand j) from inferInstance
  let resS : ∀ i : Fin 3, ProjRes A2 (sliceSummand i) := fun i =>
    match i with | 0 => resU2 0 | 1 => resU2 2 | 2 => resU2 5
  rw [show T_slice = ModuleCat.of A2 (∀ i : Fin 3, sliceSummand i) from rfl,
    eulerForm_pi_left resS T_reg
      (fun i => match i with | 0 | 1 | 2 => (finDim_resU2 _ T_reg).1)
      (fun i => match i with | 0 | 1 | 2 => (finDim_resU2 _ T_reg).2)]
  have hrow : ∀ i : Fin 3, eulerForm ℂ (sliceSummand i) T_reg =
      ∑ j : Fin 3, eulerForm ℂ (sliceSummand i) (regSummand j) := fun i =>
    eulerForm_pi_right (resS i) regSummand
      (fun j => match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => (finDim_resU2 _ _).1)
      (fun j => match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => (finDim_resU2 _ _).2)
  have ev : ∀ a b : Fin 6, eulerForm ℂ (U2 a) (U2 b) =
      ((dimU2 a 0 : ℤ) + (dimU2 a 2 : ℤ)) * (dimU2 b 1 : ℤ) -
      (dimU2 a 0 : ℤ) * (dimU2 b 0 : ℤ) - (dimU2 a 1 : ℤ) * (dimU2 b 1 : ℤ) -
      (dimU2 a 2 : ℤ) * (dimU2 b 2 : ℤ) := fun a b => by
    rw [eulerForm_U2, eigRank_U2, eigRank_U2, eigRank_U2]
  simp_rw [hrow, Fin.sum_univ_three]
  dsimp only [sliceSummand, regSummand]
  simp only [ev]
  dsimp [dimU2]

/-! ### Part 4: Refutation of `main` -/

theorem disproof_main : ¬ (type_of% @OMA.S_mo_275512.main) := by
  intro hmain
  obtain ⟨Φ, hΦ⟩ := hmain ℂ A1 A2 a1_hereditary a1_repFinite a2_hereditary a2_repFinite
    same_underlying_quiver
  let M' : {T : ModuleCat.{0} A2 // IsBasicTiltingMod T} := ⟨T_slice, T_slice_basicTilting⟩
  let N' : {T : ModuleCat.{0} A2 // IsBasicTiltingMod T} := ⟨T_reg, T_reg_basicTilting⟩
  obtain ⟨M, hM⟩ := Quotient.exists_rep (Φ.symm (Quotient.mk (basicTiltingSetoid A2) M'))
  obtain ⟨N, hN⟩ := Quotient.exists_rep (Φ.symm (Quotient.mk (basicTiltingSetoid A2) N'))
  have hM' : Φ (Quotient.mk (basicTiltingSetoid A1) M) =
      Quotient.mk (basicTiltingSetoid A2) M' :=
    (congrArg Φ hM).trans (Φ.apply_symm_apply _)
  have hN' : Φ (Quotient.mk (basicTiltingSetoid A1) N) =
      Quotient.mk (basicTiltingSetoid A2) N' :=
    (congrArg Φ hN).trans (Φ.apply_symm_apply _)
  have heq : eulerForm ℂ T_slice T_reg = eulerForm ℂ M.1 N.1 := hΦ M N M' N' hM' hN'
  have hle : eulerForm ℂ M.1 N.1 ≤ 4 := eulerForm_A1_basic_le_four M.1 N.1 M.2.2.1 N.2.2.1
  rw [eulerForm_slice_reg] at heq
  omega

end MO275512

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275512.main) := MO275512.disproof_main
