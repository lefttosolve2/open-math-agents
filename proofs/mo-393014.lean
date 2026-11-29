import OMAStatements.S_mo_393014
import Mathlib

/-!
Disproof of the statement of MathOverflow 393014.

Counterexample: C = abelian groups (ModuleCat of the integers), P = the groups killed by 4,
A = B = the kernel K of multiplication by 2 on ZMod 4 (a group of order two), i = 2.

* Over the integers every finitely generated module has projective dimension at most one
  (a submodule of a finitely generated free module over a principal ideal domain is free), so
  Ext^2 of K by K vanishes in C.
* In the full subcategory, 0 → K → ZMod 4 → K → 0 (inclusion, then multiplication by 2) is short
  exact, ZMod 4 is projective there (a map out of it is the choice of an element killed by 4) and
  the sequence does not split. The long exact sequence of Ext then shows that the Yoneda square
  of the class of this extension is a nonzero element of Ext^2 of K by K.
* An injective map sends a nonzero element to a nonzero element; contradiction.
-/

namespace Mo393014

open CategoryTheory Abelian Limits ZeroObject

universe w v u

/-- If the middle term of a short exact sequence `0 → A → R → A → 0` is projective and the
sequence does not split, then the Yoneda square of its class in `Ext^2(A, A)` is not zero. -/
lemma extClass_comp_extClass_ne_zero {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {A R : C} (f : A ⟶ R) (g : R ⟶ A) (w : f ≫ g = 0)
    (hS : (ShortComplex.mk f g w).ShortExact) [Projective R]
    (hns : ∀ r : R ⟶ A, f ≫ r ≠ 𝟙 A) :
    hS.extClass.comp hS.extClass (rfl : 1 + 1 = 2) ≠ 0 := by
  intro h
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS A hS.extClass (rfl : 1 + 1 = 2) h
  have hx : x₂ = 0 := Ext.eq_zero_of_projective (P := R) x₂
  rw [hx, Ext.comp_zero] at hx₂
  have h1 : hS.extClass.comp (Ext.mk₀ (𝟙 A)) (rfl : 1 + 0 = 1) = 0 := by
    rw [← hx₂, Ext.zero_comp]
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS A (Ext.mk₀ (𝟙 A)) (rfl : 1 + 0 = 1) h1
  obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [Ext.mk₀_comp_mk₀] at hy
  exact hns r ((Ext.mk₀_bijective _ _).1 hy)

/-- A finitely generated abelian group has projective dimension at most one. -/
lemma pd_int (M : ModuleCat.{0} ℤ) [Module.Finite ℤ M] : HasProjectiveDimensionLT M 2 := by
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' ℤ M
  have hS := LinearMap.shortExact_shortComplexKer hφ
  obtain ⟨m, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin n)) (LinearMap.ker φ)
  have h1 : Projective φ.shortComplexKer.X₁ := ModuleCat.projective_of_free b
  have h2 : Projective φ.shortComplexKer.X₂ := ModuleCat.projective_of_free (Pi.basisFun ℤ (Fin n))
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

/-- The inclusion of a full subcategory closed under kernels and finite products is left exact. -/
lemma pfl {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderFiniteProducts]
    [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] : PreservesFiniteLimits P.ι := by
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) P.ι :=
    fun f => P.preservesKernels_ι f
  exact Functor.preservesFiniteLimits_of_preservesKernels P.ι

/-- The inclusion of a full subcategory closed under cokernels and finite products is right
exact. -/
lemma pfc {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderFiniteProducts]
    [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] : PreservesFiniteColimits P.ι := by
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) P.ι :=
    fun f => P.preservesCokernels_ι f
  exact Functor.preservesFiniteColimits_of_preservesCokernels P.ι

/-- The abelian groups killed by `4`. -/
def P4 : ObjectProperty (ModuleCat.{0} ℤ) := fun M => (4 : ℤ) • 𝟙 M = 0

lemma P4_def (M : ModuleCat.{0} ℤ) : P4 M ↔ (4 : ℤ) • 𝟙 M = 0 := Iff.rfl

lemma P4_iff (M : ModuleCat.{0} ℤ) : P4 M ↔ ∀ x : M, (4 : ℤ) • x = 0 := by
  rw [P4_def]
  constructor
  · intro h x
    exact congrArg (fun φ : M ⟶ M => φ.hom x) h
  · intro h
    ext x
    exact h x

instance : P4.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    rw [P4_def] at hY ⊢
    rw [← cancel_mono f, Preadditive.zsmul_comp, Category.id_comp, zero_comp]
    have h : f ≫ ((4 : ℤ) • 𝟙 Y) = 0 := by rw [hY, comp_zero]
    rwa [Preadditive.comp_zsmul, Category.comp_id] at h

instance : P4.IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    rw [P4_def] at hX ⊢
    rw [← cancel_epi f, Preadditive.comp_zsmul, Category.comp_id, comp_zero]
    have h : ((4 : ℤ) • 𝟙 X) ≫ f = 0 := by rw [hX, zero_comp]
    rwa [Preadditive.zsmul_comp, Category.id_comp] at h

instance : P4.ContainsZero where
  exists_zero := ⟨0, isZero_zero _, by
    rw [P4_def]
    exact (isZero_zero _).eq_of_src _ _⟩

instance : P4.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨h⟩
        rw [P4_def]
        apply h.isLimit.hom_ext
        intro j
        have hj : (4 : ℤ) • 𝟙 (h.diag.obj j) = 0 := h.prop_diag_obj j
        have h' : h.π.app j ≫ ((4 : ℤ) • 𝟙 (h.diag.obj j)) = 0 := by rw [hj, comp_zero]
        rw [Preadditive.comp_zsmul, Category.comp_id] at h'
        rw [Preadditive.zsmul_comp, Category.id_comp, zero_comp]
        exact h' }

/-- Multiplication by `2` on `ZMod 4`. -/
def mu : ZMod 4 →ₗ[ℤ] ZMod 4 := (AddMonoidHom.mulLeft (2 : ZMod 4)).toIntLinearMap

lemma mu_apply (x : ZMod 4) : mu x = 2 * x := rfl

/-- The kernel of multiplication by `2` on `ZMod 4` (a group of order two). -/
abbrev K : Submodule ℤ (ZMod 4) := LinearMap.ker mu

lemma two_zsmul_K (k : K) : (2 : ℤ) • k = 0 := by
  apply Subtype.ext
  have h : mu k.1 = 0 := k.2
  rw [mu_apply] at h
  simpa using h

/-- Multiplication by `2` as a map from `ZMod 4` onto its kernel. -/
def mu' : ZMod 4 →ₗ[ℤ] K :=
  mu.codRestrict K (fun x => by
    rw [LinearMap.mem_ker, mu_apply, mu_apply]
    revert x
    decide)

lemma P4_of {M : Type} [AddCommGroup M] (h : ∀ x : M, (4 : ℤ) • x = 0) :
    P4 (ModuleCat.of ℤ M) :=
  (P4_iff _).2 h

/-- `ZMod 4` as an object of the full subcategory. -/
abbrev R4 : P4.FullSubcategory :=
  ⟨ModuleCat.of ℤ (ZMod 4), P4_of (fun x => by
    rw [zsmul_eq_mul]
    revert x
    decide)⟩

/-- The kernel of multiplication by `2` as an object of the full subcategory. -/
abbrev A2 : P4.FullSubcategory :=
  ⟨ModuleCat.of ℤ K, P4_of (fun x => by
    have h : (4 : ℤ) • x = (2 : ℤ) • ((2 : ℤ) • x) := by rw [smul_smul]; rfl
    rw [h, two_zsmul_K])⟩

/-- The inclusion of `A2` into `R4`. -/
abbrev fA : A2 ⟶ R4 := P4.homMk (ModuleCat.ofHom K.subtype)

/-- Multiplication by `2` from `R4` onto `A2`. -/
abbrev gA : R4 ⟶ A2 := P4.homMk (ModuleCat.ofHom mu')

lemma fA_gA : fA ≫ gA = 0 := by
  apply ObjectProperty.hom_ext
  ext x
  exact x.2

lemma shortExact : (ShortComplex.mk fA gA fA_gA).ShortExact := by
  have := pfl P4
  have := pfc P4
  exact
    { exact := by
        rw [← ShortComplex.exact_map_iff_of_faithful _ P4.ι, ShortComplex.moduleCat_exact_iff]
        intro x hx
        exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
      mono_f := by
        apply P4.ι.mono_of_mono_map
        exact (ModuleCat.mono_iff_injective _).mpr K.injective_subtype
      epi_g := by
        apply P4.ι.epi_of_epi_map
        apply (ModuleCat.epi_iff_surjective _).mpr
        rintro ⟨y, hy⟩
        have hy' : 2 * y = 0 := hy
        have key : ∀ y : ZMod 4, 2 * y = 0 → ∃ x : ZMod 4, 2 * x = y := by decide
        obtain ⟨x, hx⟩ := key y hy'
        exact ⟨x, Subtype.ext hx⟩ }

instance : Projective R4 where
  factors {E X} f e _ := by
    have := pfc P4
    have he : Epi (P4.ι.map e) := inferInstance
    rw [ModuleCat.epi_iff_surjective] at he
    obtain ⟨m, hm⟩ := he (f.hom.hom (1 : ZMod 4))
    have h4 : (4 : ℤ) • m = 0 := (P4_iff _).1 E.property m
    let l : ZMod 4 →+ E.obj := ZMod.lift 4 ⟨zmultiplesHom E.obj m, by simpa using h4⟩
    let L : ZMod 4 →ₗ[ℤ] E.obj :=
      { toFun := l
        map_add' := l.map_add
        map_smul' := fun n x => by simpa using map_intCast_smul l ℤ ℤ n x }
    have key : (e.hom.hom.toAddMonoidHom.comp l).comp (Int.castAddHom (ZMod 4)) =
        f.hom.hom.toAddMonoidHom.comp (Int.castAddHom (ZMod 4)) := by
      apply AddMonoidHom.ext_int
      have h1 : l ((1 : ℤ) : ZMod 4) = m := (ZMod.lift_coe 4 _ (1 : ℤ)).trans (one_zsmul m)
      change e.hom.hom (l ((1 : ℤ) : ZMod 4)) = f.hom.hom ((1 : ℤ) : ZMod 4)
      rw [h1, Int.cast_one]
      exact hm
    have hall : ∀ y : ZMod 4, e.hom.hom (l y) = f.hom.hom y := by
      intro y
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
      exact DFunLike.congr_fun key n
    refine ⟨P4.homMk (ModuleCat.ofHom L), ?_⟩
    apply ObjectProperty.hom_ext
    ext x
    exact hall x

lemma not_split (r : R4 ⟶ A2) : fA ≫ r ≠ 𝟙 A2 := by
  intro h
  have h2 : (2 : ZMod 4) ∈ K := by
    rw [LinearMap.mem_ker, mu_apply]
    decide
  have h3 : r.hom.hom (2 : ZMod 4) = (⟨2, h2⟩ : K) :=
    congrArg (fun φ : A2 ⟶ A2 => (φ.hom.hom ⟨2, h2⟩ : K)) h
  have h4 := map_smul r.hom.hom (2 : ℤ) (1 : ZMod 4)
  have e2 : ((2 : ℤ) • (1 : ZMod 4) : ZMod 4) = 2 := by decide
  rw [e2] at h4
  have h5 : (⟨2, h2⟩ : K) = 0 := h3.symm.trans (h4.trans (two_zsmul_K _))
  have h6 : (2 : ZMod 4) = 0 := congrArg Subtype.val h5
  exact absurd h6 (by decide)

instance : Module.Finite ℤ (P4.ι.obj A2) :=
  have : Finite (P4.ι.obj A2) := inferInstanceAs (Finite K)
  Module.Finite.of_finite

end Mo393014

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393014.main) := by
  intro h
  have := Mo393014.pfl Mo393014.P4
  have := Mo393014.pfc Mo393014.P4
  have : CategoryTheory.HasExt.{1} (ModuleCat.{0} ℤ) := CategoryTheory.HasExt.standard _
  have : CategoryTheory.HasExt.{1} Mo393014.P4.FullSubcategory := CategoryTheory.HasExt.standard _
  have hinj := h (ModuleCat.{0} ℤ) Mo393014.P4 Mo393014.A2 Mo393014.A2 2
  have hne := Mo393014.extClass_comp_extClass_ne_zero.{1} Mo393014.fA Mo393014.gA
    Mo393014.fA_gA Mo393014.shortExact Mo393014.not_split
  have := Mo393014.pd_int (Mo393014.P4.ι.obj Mo393014.A2)
  apply hne
  apply hinj
  exact (CategoryTheory.Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl).trans
    (CategoryTheory.Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl).symm
