import OMAStatements.S_mo_510324
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Order.Group.Int
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Lifting of equivalence of certain derived categories

Affirmative solution to https://mathoverflow.net/questions/510324.

Let `R` be a principal ideal domain with fraction field `K`, and let `B` and `C` be finitely
generated `R`-free `R`-algebras. We prove that any `R`-linear triangulated equivalence
`D^b(L_B) ≌ D^b(L_C)` between the bounded derived categories of `B`-lattices and `C`-lattices
induces a `K`-linear triangulated equivalence
`D^b((K ⊗[R] B)-mod) ≌ D^b((K ⊗[R] C)-mod)`.

For any finitely generated `R`-free `R`-algebra `A`, consider the thick triangulated subcategory
of `R`-torsion objects `X` of `D^b(L_A)` characterized by `∃ r : R, r ≠ 0 ∧ r • 𝟙 X = 0`.
1. In the Verdier quotient `D^b(L_A) / tors`, multiplication by every nonzero `r : R` is
   invertible, endowing `D^b(L_A) / tors` with a canonical `K`-linear triangulated structure, and
   any `R`-linear triangulated equivalence `D^b(L_B) ≌ D^b(L_C)` preserves `R`-torsion objects and
   descends to a `K`-linear triangulated equivalence `D^b(L_B) / tors ≌ D^b(L_C) / tors`.
2. Exact scalar extension `K ⊗[R] -` maps `L_A` to `(K ⊗[R] A)-mod`, kills exact-acyclic bounded
   lattice complexes and `R`-torsion objects, and descends to a `K`-linear triangulated functor
   `Ψ : D^b(L_A) / tors ⥤ D^b((K ⊗[R] A)-mod)`.
3. Using that `R` is a PID, every bounded complex over `K ⊗[R] A` admits a bounded `A`-lattice
   model (`exists_lattice_model`), every bounded lattice complex whose scalar extension is acyclic
   lies in `tors` by amplitude induction via lattice subcomplex truncation
   (`isRTorsion_of_extComplex_acyclic`), and denominator clearing on chain maps and chain
   homotopies yields fullness and faithfulness of `Ψ`, proving `Ψ` is a `K`-linear triangulated
   equivalence.
-/

namespace MO510324Proof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated ZeroObject OMA.S_mo_510324
open scoped TensorProduct ModuleCat.Algebra

universe u

/-! ### Section 1: `R`-torsion Verdier quotient and `K`-linearization -/

section RTorsion

lemma additive_shift_linear (R : Type*) [CommRing R] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear R]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [L.Additive] [L.Linear R]
    [L.CommShift ℤ] (n : ℤ) : (shiftFunctor D n).Linear R := by
  have hcomp : (L ⋙ shiftFunctor D n).Linear R :=
    Functor.linear_of_iso R (L.commShiftIso n)
  exact (Localization.functor_linear_iff L W R (L ⋙ shiftFunctor D n) (shiftFunctor D n)).1 hcomp

def isRTorsion (R : Type*) [CommRing R] (D : Type*) [Category* D] [Preadditive D] [Linear R D] :
    ObjectProperty D :=
  fun X => ∃ r : R, r ≠ 0 ∧ r • (𝟙 X : X ⟶ X) = 0

instance isRTorsion_closedIso (R : Type*) [CommRing R] (D : Type*) [Category* D]
    [Preadditive D] [Linear R D] : (isRTorsion R D).IsClosedUnderIsomorphisms where
  of_iso {X Y} e := by
    rintro ⟨r, hr, hX⟩
    refine ⟨r, hr, ?_⟩
    have heq : r • (𝟙 Y : Y ⟶ Y) = e.inv ≫ (r • 𝟙 X) ≫ e.hom := by
      simp [Linear.smul_comp, Linear.comp_smul]
    rw [heq, hX, zero_comp, comp_zero]

instance isRTorsion_containsZero (R : Type*) [CommRing R] [IsDomain R] (D : Type*) [Category* D]
    [Preadditive D] [Linear R D] [HasZeroObject D] : (isRTorsion R D).ContainsZero where
  exists_zero := ⟨0, isZero_zero D, 1, one_ne_zero, by simp⟩

instance isRTorsion_shift (R : Type*) [CommRing R] (D : Type*) [Category* D]
    [Preadditive D] [Linear R D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Linear R] : (isRTorsion R D).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift := fun X ⟨r, hr, hX⟩ => ⟨r, hr, by
        have h := Functor.Linear.map_smul (F := shiftFunctor D n) (𝟙 X) r
        rw [hX, CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_id] at h
        exact h.symm⟩ }

instance isRTorsion_closed₂ (R : Type*) [CommRing R] [IsDomain R] (D : Type*) [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear R D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] :
    (isRTorsion R D).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' <| by
    intro T hT ⟨r₁, hr₁, h₁⟩ ⟨r₃, hr₃, h₃⟩
    have hkill : (r₃ • 𝟙 T.obj₂) ≫ T.mor₂ = 0 := by
      calc (r₃ • 𝟙 T.obj₂) ≫ T.mor₂ = r₃ • (T.mor₂ ≫ 𝟙 T.obj₃) := by
            rw [Linear.smul_comp, Category.id_comp, Category.comp_id]
        _ = T.mor₂ ≫ (r₃ • 𝟙 T.obj₃) := by rw [Linear.comp_smul]
        _ = 0 := by rw [h₃, comp_zero]
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT (r₃ • 𝟙 T.obj₂) hkill
    refine ⟨r₁ * r₃, mul_ne_zero hr₁ hr₃, ?_⟩
    calc (r₁ * r₃) • 𝟙 T.obj₂ = r₁ • (g ≫ T.mor₁) := by rw [mul_smul, hg]
      _ = g ≫ (r₁ • 𝟙 T.obj₁) ≫ T.mor₁ := by simp [Linear.smul_comp, Linear.comp_smul]
      _ = 0 := by rw [h₁, zero_comp, comp_zero]

instance isRTorsion_triangulated (R : Type*) [CommRing R] [IsDomain R] (D : Type*) [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear R D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear R]
    [Pretriangulated D] : (isRTorsion R D).IsTriangulated where

lemma smul_id_mem_isRTorsion_trW {R : Type*} [CommRing R] [IsDomain R] {D : Type*} [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear R D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear R]
    [Pretriangulated D] (X : D) {r : R} (hr : r ≠ 0) :
    (isRTorsion R D).trW (r • 𝟙 X) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle (r • 𝟙 X)
  refine ⟨Z, g, h, hT, r * r, mul_ne_zero hr hr, ?_⟩
  have hkill : (r • 𝟙 Z) ≫ h = 0 := by
    have hsh : (shiftFunctor D (1 : ℤ)).map (r • 𝟙 X) = r • 𝟙 (X⟦(1 : ℤ)⟧) := by
      rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
    calc (r • 𝟙 Z) ≫ h = h ≫ (r • 𝟙 (X⟦(1 : ℤ)⟧)) := by simp [Linear.smul_comp, Linear.comp_smul]
      _ = h ≫ (r • 𝟙 X)⟦(1 : ℤ)⟧' := by rw [hsh]
      _ = 0 := comp_distTriang_mor_zero₃₁ _ hT
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ hT (r • 𝟙 Z) hkill
  dsimp [Triangle.mk] at u hu
  calc (r * r) • 𝟙 Z = r • (u ≫ g) := by rw [mul_smul, hu]
    _ = u ≫ ((r • 𝟙 X) ≫ g) := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    _ = 0 := by
      have h12 : (r • 𝟙 X) ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      rw [h12, comp_zero]

abbrev TorsQuot (R : Type*) [CommRing R] [IsDomain R] (D : Type*) [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear R D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear R]
    [Pretriangulated D] [IsTriangulated D] :=
  (isRTorsion R D).trW.Localization

lemma isIso_smul_id_torsQuot {R : Type*} [CommRing R] [IsDomain R] {D : Type*} [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear R D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear R]
    [Pretriangulated D] [IsTriangulated D] (Y : TorsQuot R D) {r : R} (hr : r ≠ 0) :
    IsIso (r • 𝟙 Y) := by
  let Q := (isRTorsion R D).trW.Q
  let X := Q.objPreimage Y
  let e : Q.obj X ≅ Y := Q.objObjPreimageIso Y
  have hQX : IsIso (r • 𝟙 (Q.obj X)) := by
    have heq : r • 𝟙 (Q.obj X) = Q.map (r • 𝟙 X) := by
      rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
    rw [heq]
    exact Localization.inverts Q (isRTorsion R D).trW _ (smul_id_mem_isRTorsion_trW X hr)
  have heq : r • 𝟙 Y = e.inv ≫ (r • 𝟙 (Q.obj X)) ≫ e.hom := by
    simp [Linear.smul_comp, Linear.comp_smul]
  rw [heq]
  infer_instance

noncomputable def endK (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (hinv : ∀ (X : E) {r : R}, r ≠ 0 → IsIso (r • 𝟙 X)) (X : E) (k : K) : X ⟶ X :=
  let r : R := (IsFractionRing.div_surjective (A := R) k).choose
  let s : R := (IsFractionRing.div_surjective (A := R) k).choose_spec.choose
  let hsM : s ∈ nonZeroDivisors R :=
    (IsFractionRing.div_surjective (A := R) k).choose_spec.choose_spec.1
  let _ : IsIso (s • 𝟙 X) := hinv X (mem_nonZeroDivisors_iff_ne_zero.1 hsM)
  r • inv (s • 𝟙 X)

lemma endK_spec {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (hinv : ∀ (X : E) {r : R}, r ≠ 0 → IsIso (r • 𝟙 X)) (X : E)
    (r s : R) (hs : s ≠ 0) :
    (s • 𝟙 X) ≫ endK R K hinv X (algebraMap R K r / algebraMap R K s) = r • 𝟙 X := by
  let k := algebraMap R K r / algebraMap R K s
  let r' : R := (IsFractionRing.div_surjective (A := R) k).choose
  let s' : R := (IsFractionRing.div_surjective (A := R) k).choose_spec.choose
  have hs'M : s' ∈ nonZeroDivisors R :=
    (IsFractionRing.div_surjective (A := R) k).choose_spec.choose_spec.1
  have hk : algebraMap R K r' / algebraMap R K s' = k :=
    (IsFractionRing.div_surjective (A := R) k).choose_spec.choose_spec.2
  have hs' : s' ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hs'M
  have hsK : algebraMap R K s ≠ 0 :=
    fun h => hs ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h)
  have hs'K : algebraMap R K s' ≠ 0 :=
    fun h => hs' ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h)
  have hrs : r' * s = r * s' := IsFractionRing.injective R K (by
    rw [map_mul, map_mul]; exact (div_eq_div_iff hs'K hsK).1 hk)
  have : IsIso (s' • 𝟙 X) := hinv X hs'
  have hdef : endK R K hinv X k = r' • inv (s' • 𝟙 X) := rfl
  rw [← cancel_mono (s' • 𝟙 X)]
  calc ((s • 𝟙 X) ≫ endK R K hinv X k) ≫ (s' • 𝟙 X)
      = (s • 𝟙 X) ≫ (r' • inv (s' • 𝟙 X)) ≫ (s' • 𝟙 X) := by rw [hdef, Category.assoc]
    _ = (r' * s) • 𝟙 X := by
        have h1 : (r' • inv (s' • 𝟙 X)) ≫ (s' • 𝟙 X) = r' • 𝟙 X := by
          rw [Linear.smul_comp, IsIso.inv_hom_id]
        rw [h1, Linear.comp_smul, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]
    _ = (r • 𝟙 X) ≫ (s' • 𝟙 X) := by
        rw [hrs, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]

lemma endK_spec_right {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (hinv : ∀ (X : E) {r : R}, r ≠ 0 → IsIso (r • 𝟙 X)) (X : E)
    (r s : R) (hs : s ≠ 0) :
    endK R K hinv X (algebraMap R K r / algebraMap R K s) ≫ (s • 𝟙 X) = r • 𝟙 X := by
  rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp (endK R K hinv X _),
    ← Linear.smul_comp]
  exact endK_spec hinv X r s hs

lemma endK_algebraMap (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (hinv : ∀ (X : E) {r : R}, r ≠ 0 → IsIso (r • 𝟙 X)) (X : E) (r : R) :
    endK R K hinv X (algebraMap R K r) = r • 𝟙 X := by
  have h1 := endK_spec (K := K) hinv X r 1 one_ne_zero
  rw [map_one, div_one, one_smul, Category.id_comp] at h1
  exact h1

lemma endK_add {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (hinv : ∀ (X : E) {r : R}, r ≠ 0 → IsIso (r • 𝟙 X)) (X : E) (a b : K) :
    endK R K hinv X (a + b) = endK R K hinv X a + endK R K hinv X b := by
  obtain ⟨r₁, s₁, hs₁M, rfl⟩ := IsFractionRing.div_surjective (A := R) a
  obtain ⟨r₂, s₂, hs₂M, rfl⟩ := IsFractionRing.div_surjective (A := R) b
  have hs₁ : s₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hs₁M
  have hs₂ : s₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hs₂M
  have hs₁K : algebraMap R K s₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs₁M
  have hs₂K : algebraMap R K s₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs₂M
  have hadd : algebraMap R K r₁ / algebraMap R K s₁ + algebraMap R K r₂ / algebraMap R K s₂ =
      algebraMap R K (r₁ * s₂ + s₁ * r₂) / algebraMap R K (s₁ * s₂) := by
    rw [div_add_div _ _ hs₁K hs₂K, map_add, map_mul, map_mul, map_mul]
  have : IsIso ((s₁ * s₂) • 𝟙 X) := hinv X (mul_ne_zero hs₁ hs₂)
  rw [← cancel_epi ((s₁ * s₂) • 𝟙 X), hadd, endK_spec hinv X _ _ (mul_ne_zero hs₁ hs₂),
    Preadditive.comp_add]
  have h₁ : ((s₁ * s₂) • 𝟙 X) ≫ endK R K hinv X (algebraMap R K r₁ / algebraMap R K s₁) =
      (r₁ * s₂) • 𝟙 X := by
    rw [mul_comm s₁ s₂, mul_smul, Linear.smul_comp,
      endK_spec hinv X r₁ s₁ hs₁, smul_smul, mul_comm]
  have h₂ : ((s₁ * s₂) • 𝟙 X) ≫ endK R K hinv X (algebraMap R K r₂ / algebraMap R K s₂) =
      (s₁ * r₂) • 𝟙 X := by
    rw [mul_smul, Linear.smul_comp,
      endK_spec hinv X r₂ s₂ hs₂, smul_smul]
  rw [h₁, h₂, add_smul]

lemma endK_mul {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (hinv : ∀ (X : E) {r : R}, r ≠ 0 → IsIso (r • 𝟙 X)) (X : E) (a b : K) :
    endK R K hinv X (a * b) = endK R K hinv X a ≫ endK R K hinv X b := by
  obtain ⟨r₁, s₁, hs₁M, rfl⟩ := IsFractionRing.div_surjective (A := R) a
  obtain ⟨r₂, s₂, hs₂M, rfl⟩ := IsFractionRing.div_surjective (A := R) b
  have hs₁ : s₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hs₁M
  have hs₂ : s₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hs₂M
  have hmul : (algebraMap R K r₁ / algebraMap R K s₁) *
      (algebraMap R K r₂ / algebraMap R K s₂) =
      algebraMap R K (r₁ * r₂) / algebraMap R K (s₁ * s₂) := by
    rw [div_mul_div_comm, map_mul, map_mul]
  have : IsIso (s₁ • 𝟙 X) := hinv X hs₁
  have : IsIso (s₂ • 𝟙 X) := hinv X hs₂
  rw [← cancel_epi (s₁ • 𝟙 X), ← cancel_mono (s₂ • 𝟙 X), hmul]
  calc ((s₁ • 𝟙 X) ≫ endK R K hinv X (algebraMap R K (r₁ * r₂) / algebraMap R K (s₁ * s₂))) ≫
        (s₂ • 𝟙 X)
      = ((s₁ * s₂) • 𝟙 X) ≫
          endK R K hinv X (algebraMap R K (r₁ * r₂) / algebraMap R K (s₁ * s₂)) := by
        rw [Category.assoc, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
          Linear.smul_comp, Category.id_comp, Category.id_comp, smul_smul, mul_smul]
    _ = (r₁ • 𝟙 X) ≫ (r₂ • 𝟙 X) := by
        rw [endK_spec hinv X _ _ (mul_ne_zero hs₁ hs₂), Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, smul_smul]
    _ = ((s₁ • 𝟙 X) ≫ (endK R K hinv X (algebraMap R K r₁ / algebraMap R K s₁) ≫
          endK R K hinv X (algebraMap R K r₂ / algebraMap R K s₂))) ≫ (s₂ • 𝟙 X) := by
        rw [← endK_spec (K := K) hinv X r₁ s₁ hs₁, ← endK_spec_right (K := K) hinv X r₂ s₂ hs₂]
        simp only [Category.assoc]

lemma endK_comm {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (hinv : ∀ (X : E) {r : R}, r ≠ 0 → IsIso (r • 𝟙 X))
    {X Y : E} (f : X ⟶ Y) (k : K) :
    endK R K hinv X k ≫ f = f ≫ endK R K hinv Y k := by
  obtain ⟨r, s, hsM, rfl⟩ := IsFractionRing.div_surjective (A := R) k
  have hs : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hsM
  have : IsIso (s • 𝟙 X) := hinv X hs
  have : IsIso (s • 𝟙 Y) := hinv Y hs
  let k := algebraMap R K r / algebraMap R K s
  rw [← cancel_epi (s • 𝟙 X), ← cancel_mono (s • 𝟙 Y)]
  calc ((s • 𝟙 X) ≫ (endK R K hinv X k ≫ f)) ≫ (s • 𝟙 Y)
      = ((s • 𝟙 X) ≫ endK R K hinv X k) ≫ f ≫ (s • 𝟙 Y) := by simp only [Category.assoc]
    _ = (r * s) • f := by
        rw [endK_spec hinv X r s hs, Linear.comp_smul, Linear.smul_comp, Category.id_comp,
          Category.comp_id, smul_smul]
    _ = (s • 𝟙 X) ≫ f ≫ (r • 𝟙 Y) := by
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id,
          smul_smul, mul_comm]
    _ = ((s • 𝟙 X) ≫ (f ≫ endK R K hinv Y k)) ≫ (s • 𝟙 Y) := by
        rw [← endK_spec_right (K := K) hinv Y r s hs]; simp only [Category.assoc, k]

noncomputable abbrev linearOfInvertible (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (hinv : ∀ (X : E) {r : R}, r ≠ 0 → IsIso (r • 𝟙 X)) : Linear K E where
  homModule X Y :=
    { smul := fun k f => endK R K hinv X k ≫ f
      one_smul := fun f => by
        change endK R K hinv X 1 ≫ f = f
        rw [← map_one (algebraMap R K), endK_algebraMap, one_smul, Category.id_comp]
      mul_smul := fun a b f => by
        change endK R K hinv X (a * b) ≫ f =
          endK R K hinv X a ≫ endK R K hinv X b ≫ f
        rw [endK_mul, Category.assoc]
      smul_zero := fun _ => comp_zero
      smul_add := fun _ _ _ => Preadditive.comp_add _ _ _ _ _ _
      add_smul := fun a b f => by
        change endK R K hinv X (a + b) ≫ f = _
        rw [endK_add]; exact Preadditive.add_comp _ _ _ _ _ _
      zero_smul := fun f => by
        change endK R K hinv X 0 ≫ f = 0
        rw [← map_zero (algebraMap R K), endK_algebraMap, zero_smul, zero_comp] }
  smul_comp _ _ _ _ f g := Category.assoc _ f g
  comp_smul X Y _ f a g := by
    change f ≫ endK R K hinv Y a ≫ g = endK R K hinv X a ≫ f ≫ g
    rw [← Category.assoc, ← endK_comm hinv f a, Category.assoc]

lemma linearOfInvertible_algebraMap (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (hinv : ∀ (X : E) {r : R}, r ≠ 0 → IsIso (r • 𝟙 X))
    {X Y : E} (r : R) (f : X ⟶ Y) :
    @HSMul.hSMul K (X ⟶ Y) (X ⟶ Y)
      (@instHSMul K (X ⟶ Y) ((linearOfInvertible R K hinv).homModule X Y).toSMul)
      (algebraMap R K r) f = r • f := by
  change endK R K hinv X (algebraMap R K r) ≫ f = r • f
  rw [endK_algebraMap, Linear.smul_comp, Category.id_comp]

lemma functor_linearK_of_linearR (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {E₁ E₂ : Type*} [Category* E₁] [Category* E₂] [Preadditive E₁] [Preadditive E₂]
    [Linear R E₁] [Linear R E₂] [Linear K E₁] [Linear K E₂]
    (h₁ : ∀ {X Y : E₁} (r : R) (f : X ⟶ Y), (algebraMap R K r) • f = r • f)
    (h₂ : ∀ {X Y : E₂} (r : R) (f : X ⟶ Y), (algebraMap R K r) • f = r • f)
    (F : E₁ ⥤ E₂) [F.Linear R] : F.Linear K where
  map_smul {X Y} f k := by
    obtain ⟨r, s, hsM, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    have hsK : algebraMap R K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hsM
    have hmul : algebraMap R K s * (algebraMap R K r / algebraMap R K s) = algebraMap R K r :=
      mul_div_cancel₀ _ hsK
    have key : algebraMap R K s • F.map ((algebraMap R K r / algebraMap R K s) • f) =
        algebraMap R K s • ((algebraMap R K r / algebraMap R K s) • F.map f) := by
      rw [h₂, ← Functor.Linear.map_smul, ← h₁, smul_smul, hmul, h₁, Functor.Linear.map_smul, ← h₂]
      symm; rw [smul_smul, hmul]
    calc F.map ((algebraMap R K r / algebraMap R K s) • f)
        = (algebraMap R K s)⁻¹ • (algebraMap R K s •
            F.map ((algebraMap R K r / algebraMap R K s) • f)) := by
          rw [smul_smul, inv_mul_cancel₀ hsK, one_smul]
      _ = (algebraMap R K s)⁻¹ • (algebraMap R K s •
            ((algebraMap R K r / algebraMap R K s) • F.map f)) := by rw [key]
      _ = (algebraMap R K r / algebraMap R K s) • F.map f := by
          rw [smul_smul, inv_mul_cancel₀ hsK, one_smul]

lemma equivalence_inverse_linear (R : Type*) [CommRing R]
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂] [Preadditive D₁] [Preadditive D₂]
    [Linear R D₁] [Linear R D₂] (E : D₁ ≌ D₂) [E.functor.Linear R] :
    E.inverse.Linear R where
  map_smul {X Y} f r := E.functor.map_injective (by
    have h1 : E.functor.map (E.inverse.map (r • f)) =
        E.counitIso.hom.app X ≫ (r • f) ≫ E.counitIso.inv.app Y := by simp
    have h2 : E.functor.map (E.inverse.map f) =
        E.counitIso.hom.app X ≫ f ≫ E.counitIso.inv.app Y := by simp
    rw [h1, Functor.Linear.map_smul, h2, Linear.smul_comp, Linear.comp_smul])

lemma compose_linearTriangulatedEquiv (K : Type*) [CommRing K]
    {D₁ D₂ D₃ : Type*} [Category* D₁] [Category* D₂] [Category* D₃]
    [HasZeroObject D₁] [HasZeroObject D₂] [HasZeroObject D₃]
    [HasShift D₁ ℤ] [HasShift D₂ ℤ] [HasShift D₃ ℤ]
    [Preadditive D₁] [Preadditive D₂] [Preadditive D₃]
    [Linear K D₁] [Linear K D₂] [Linear K D₃]
    [∀ n : ℤ, (shiftFunctor D₁ n).Additive]
    [∀ n : ℤ, (shiftFunctor D₂ n).Additive]
    [∀ n : ℤ, (shiftFunctor D₃ n).Additive]
    [Pretriangulated D₁] [Pretriangulated D₂] [Pretriangulated D₃]
    (h₁₂ : NonemptyLinearTriangulatedEquiv K D₁ D₂)
    (h₂₃ : NonemptyLinearTriangulatedEquiv K D₂ D₃) :
    NonemptyLinearTriangulatedEquiv K D₁ D₃ := by
  obtain ⟨E₁, _, _, _⟩ := h₁₂
  obtain ⟨E₂, _, _, _⟩ := h₂₃
  exact ⟨E₁.trans E₂, inferInstanceAs ((E₁.functor ⋙ E₂.functor).CommShift ℤ),
    inferInstanceAs ((E₁.functor ⋙ E₂.functor).IsTriangulated),
    inferInstanceAs ((E₁.functor ⋙ E₂.functor).Linear K)⟩

lemma symm_linearTriangulatedEquiv (K : Type*) [CommRing K]
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [HasZeroObject D₁] [HasZeroObject D₂] [HasShift D₁ ℤ] [HasShift D₂ ℤ]
    [Preadditive D₁] [Preadditive D₂] [Linear K D₁] [Linear K D₂]
    [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [∀ n : ℤ, (shiftFunctor D₂ n).Additive]
    [Pretriangulated D₁] [Pretriangulated D₂]
    (h : NonemptyLinearTriangulatedEquiv K D₁ D₂) :
    NonemptyLinearTriangulatedEquiv K D₂ D₁ := by
  obtain ⟨E, _, _, _⟩ := h
  exact
    let _ : E.inverse.CommShift ℤ := E.commShiftInverse ℤ
    have : E.toAdjunction.CommShift ℤ := E.toAdjunction.commShift_of_leftAdjoint ℤ
    ⟨E.symm, E.commShiftInverse ℤ, E.toAdjunction.isTriangulated_rightAdjoint,
      equivalence_inverse_linear K E⟩

lemma lift_isTriangulated {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    [Preadditive C] [Preadditive D] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated C] [Pretriangulated D] [Pretriangulated E]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.IsCompatibleWithShift ℤ] [L.mapArrow.EssSurj] [L.CommShift ℤ] [L.IsTriangulated]
    (F : C ⥤ E) [F.CommShift ℤ] [F.IsTriangulated] (hF : W.IsInvertedBy F) :
    ∃ (G : D ⥤ E) (_ : Localization.Lifting L W F G) (_ : G.CommShift ℤ),
      G.IsTriangulated := by
  let G : D ⥤ E := Localization.lift F hF L
  let : G.CommShift ℤ := Functor.commShiftOfLocalization L W ℤ F G
  have : G.IsTriangulated :=
    Functor.isTriangulated_of_precomp_iso (Localization.Lifting.iso L W F G)
  exact ⟨G, inferInstance, inferInstance, inferInstance⟩

lemma torsQuot_equiv (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [HasZeroObject D₁] [HasZeroObject D₂] [HasShift D₁ ℤ] [HasShift D₂ ℤ]
    [Preadditive D₁] [Preadditive D₂] [Linear R D₁] [Linear R D₂]
    [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [∀ n : ℤ, (shiftFunctor D₂ n).Additive]
    [∀ n : ℤ, (shiftFunctor D₁ n).Linear R] [∀ n : ℤ, (shiftFunctor D₂ n).Linear R]
    [Pretriangulated D₁] [Pretriangulated D₂] [IsTriangulated D₁] [IsTriangulated D₂]
    (h : NonemptyLinearTriangulatedEquiv R D₁ D₂) :
    (letI : Linear K (TorsQuot R D₁) :=
       linearOfInvertible R K (fun Y _ hr => isIso_smul_id_torsQuot Y hr)
     let : Linear K (TorsQuot R D₂) :=
       linearOfInvertible R K (fun Y _ hr => isIso_smul_id_torsQuot Y hr)
     NonemptyLinearTriangulatedEquiv K (TorsQuot R D₁) (TorsQuot R D₂)) := by
  let : Linear K (TorsQuot R D₁) :=
    linearOfInvertible R K (fun Y _ hr => isIso_smul_id_torsQuot Y hr)
  let : Linear K (TorsQuot R D₂) :=
    linearOfInvertible R K (fun Y _ hr => isIso_smul_id_torsQuot Y hr)
  obtain ⟨E, hcs, htr, hlin⟩ := h
  let _ : E.inverse.CommShift ℤ := E.commShiftInverse ℤ
  have : E.toAdjunction.CommShift ℤ := E.toAdjunction.commShift_of_leftAdjoint ℤ
  have hinvTr : E.inverse.IsTriangulated := E.toAdjunction.isTriangulated_rightAdjoint
  have hinvLin : E.inverse.Linear R := equivalence_inverse_linear R E
  let W₁ := (isRTorsion R D₁).trW
  let W₂ := (isRTorsion R D₂).trW
  let Q₁ := W₁.Q
  let Q₂ := W₂.Q
  have hinv₁ : W₁.IsInvertedBy (E.functor ⋙ Q₂) := by
    rintro X Y f ⟨Z, g, hf, hT, r, hr, hZ⟩
    have hmem : W₂ (E.functor.map f) := by
      refine ⟨E.functor.obj Z, E.functor.map g,
        E.functor.map hf ≫ (E.functor.commShiftIso (1 : ℤ)).hom.app X,
        E.functor.map_distinguished _ hT, r, hr, ?_⟩
      rw [← CategoryTheory.Functor.map_id, ← Functor.Linear.map_smul, hZ,
        CategoryTheory.Functor.map_zero]
    exact Localization.inverts Q₂ W₂ _ hmem
  have hinv₂ : W₂.IsInvertedBy (E.inverse ⋙ Q₁) := by
    rintro X Y f ⟨Z, g, hf, hT, r, hr, hZ⟩
    have hmem : W₁ (E.inverse.map f) := by
      refine ⟨E.inverse.obj Z, E.inverse.map g,
        E.inverse.map hf ≫ (E.inverse.commShiftIso (1 : ℤ)).hom.app X,
        E.inverse.map_distinguished _ hT, r, hr, ?_⟩
      rw [← CategoryTheory.Functor.map_id, ← Functor.Linear.map_smul, hZ,
        CategoryTheory.Functor.map_zero]
    exact Localization.inverts Q₁ W₁ _ hmem
  have : Q₁.mapArrow.EssSurj := Localization.essSurj_mapArrow Q₁ W₁
  have : Q₂.mapArrow.EssSurj := Localization.essSurj_mapArrow Q₂ W₂
  obtain ⟨G₁, hL₁, hcs₁, htr₁⟩ := lift_isTriangulated Q₁ W₁ (E.functor ⋙ Q₂) hinv₁
  obtain ⟨G₂, hL₂, hcs₂, htr₂⟩ := lift_isTriangulated Q₂ W₂ (E.inverse ⋙ Q₁) hinv₂
  have : G₁.Linear R :=
    (Localization.functor_linear_iff Q₁ W₁ R (E.functor ⋙ Q₂) G₁).1 inferInstance
  have hlinK : G₁.Linear K := functor_linearK_of_linearR R K
    (fun r f => linearOfInvertible_algebraMap R K _ r f)
    (fun r f => linearOfInvertible_algebraMap R K _ r f) G₁
  have : Localization.Lifting Q₁ W₁ (E.functor ⋙ Q₂ ⋙ G₂) (G₁ ⋙ G₂) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.Lifting.iso Q₁ W₁ (E.functor ⋙ Q₂) G₁) G₂ ≪≫
      Functor.associator _ _ _⟩
  have : Localization.Lifting Q₂ W₂ (E.inverse ⋙ Q₁ ⋙ G₁) (G₂ ⋙ G₁) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.Lifting.iso Q₂ W₂ (E.inverse ⋙ Q₁) G₂) G₁ ≪≫
      Functor.associator _ _ _⟩
  let uIso : 𝟭 (TorsQuot R D₁) ≅ G₁ ⋙ G₂ :=
    Localization.liftNatIso Q₁ W₁ Q₁ (E.functor ⋙ Q₂ ⋙ G₂) (𝟭 _) (G₁ ⋙ G₂)
      ((Functor.leftUnitor Q₁).symm ≪≫ Functor.isoWhiskerRight E.unitIso Q₁ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft E.functor
          (Localization.Lifting.iso Q₂ W₂ (E.inverse ⋙ Q₁) G₂).symm)
  let cIso : G₂ ⋙ G₁ ≅ 𝟭 (TorsQuot R D₂) :=
    Localization.liftNatIso Q₂ W₂ (E.inverse ⋙ Q₁ ⋙ G₁) Q₂ (G₂ ⋙ G₁) (𝟭 _)
      (Functor.isoWhiskerLeft E.inverse
          (Localization.Lifting.iso Q₁ W₁ (E.functor ⋙ Q₂) G₁) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight E.counitIso Q₂ ≪≫ Functor.leftUnitor Q₂)
  let Eqv : TorsQuot R D₁ ≌ TorsQuot R D₂ := CategoryTheory.Equivalence.mk G₁ G₂ uIso cIso
  exact ⟨Eqv, hcs₁, htr₁, hlinK⟩

end RTorsion

/-! ### Section 2: `A`-lattices over a PID and scalar extension `K ⊗[R] (-)` -/

section ScalarExt

variable (R K A : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring A] [Algebra R A] [Module.Finite R A] [Module.Free R A]

omit [Module.Free R A] in
lemma lattice_submodule {M : LatticeCat R A} (N : Submodule A M.obj) :
    isLattice R A (ModuleCat.of A N) := by
  have hfinA : Module.Finite A M.obj := M.property.1
  have hfreeR : Module.Free R ((ModuleCat.restrictScalars (algebraMap R A)).obj M.obj) :=
    M.property.2
  let MR := (ModuleCat.restrictScalars (algebraMap R A)).obj M.obj
  let NR : Submodule R MR :=
    { carrier := N.carrier
      add_mem' := N.add_mem'
      zero_mem' := N.zero_mem'
      smul_mem' := fun r x hx => N.smul_mem (algebraMap R A r) hx }
  have hfgMR : Module.Finite R MR := by
    have : Module.Finite A MR := hfinA
    have : IsScalarTower R A MR := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    exact Module.Finite.trans A MR
  have : Module.Finite R MR := hfgMR
  have : IsNoetherian R MR := inferInstance
  have hfgNR : Module.Finite R NR := inferInstance
  have : Module.IsTorsionFree R MR := inferInstance
  have : Module.IsTorsionFree R NR := inferInstance
  have hfreeNR : Module.Free R NR := Module.free_of_finite_type_torsion_free'
  let eNR : NR ≃ₗ[R] (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A N) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨?_, Module.Free.of_equiv eNR⟩
  classical
  obtain ⟨sN, hsN⟩ := hfgNR.fg_top
  refine ⟨⟨sN.image (fun x : NR => (⟨x.1, x.2⟩ : N)), ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have hx : (⟨x.1, x.2⟩ : NR) ∈ Submodule.span R (sN : Set NR) := hsN ▸ Submodule.mem_top
  have hsub : ∀ y : NR, y ∈ Submodule.span R (sN : Set NR) →
      (⟨y.1, y.2⟩ : N) ∈ Submodule.span A (sN.image (fun z : NR => (⟨z.1, z.2⟩ : N)) : Set N) :=
    fun y hy => Submodule.span_induction
      (fun z hz => Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))
      (Submodule.zero_mem _)
      (fun _ _ _ _ hu hv => Submodule.add_mem _ hu hv)
      (fun r _ _ hu => Submodule.smul_mem _ (algebraMap R A r) hu) hy
  exact hsub ⟨x.1, x.2⟩ hx

/-- Wrapper type for `K ⊗[R] M` carrying its clean left `(K ⊗[R] A)`-module structure. -/
structure ExtCarrier (R K A : Type u) [CommRing R] [Field K] [Algebra R K]
    [Ring A] [Algebra R A] (M : ModuleCat.{u} A) : Type u where
  val : K ⊗[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj M)

namespace ExtCarrier

variable {R K A}

noncomputable instance instZero (M : ModuleCat.{u} A) : Zero (ExtCarrier R K A M) := ⟨⟨0⟩⟩
noncomputable instance instAdd (M : ModuleCat.{u} A) : Add (ExtCarrier R K A M) :=
  ⟨fun x y => ⟨x.val + y.val⟩⟩
noncomputable instance instNeg (M : ModuleCat.{u} A) : Neg (ExtCarrier R K A M) :=
  ⟨fun x => ⟨-x.val⟩⟩
noncomputable instance instSub (M : ModuleCat.{u} A) : Sub (ExtCarrier R K A M) :=
  ⟨fun x y => ⟨x.val - y.val⟩⟩
noncomputable instance instNSMul (M : ModuleCat.{u} A) : SMul ℕ (ExtCarrier R K A M) :=
  ⟨fun n x => ⟨n • x.val⟩⟩
noncomputable instance instZSMul (M : ModuleCat.{u} A) : SMul ℤ (ExtCarrier R K A M) :=
  ⟨fun n x => ⟨n • x.val⟩⟩

noncomputable instance instAddCommGroup (M : ModuleCat.{u} A) :
    AddCommGroup (ExtCarrier R K A M) :=
  Function.Injective.addCommGroup (f := ExtCarrier.val)
    (fun a b h => by cases a; cases b; exact congrArg mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
@[simp] lemma zero_val (M : ModuleCat.{u} A) : (0 : ExtCarrier R K A M).val = 0 := rfl
omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
@[simp] lemma add_val (M : ModuleCat.{u} A) (x y : ExtCarrier R K A M) :
    (x + y).val = x.val + y.val := rfl
omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
@[simp] lemma sub_val (M : ModuleCat.{u} A) (x y : ExtCarrier R K A M) :
    (x - y).val = x.val - y.val := rfl

noncomputable def aMul (M : ModuleCat.{u} A) (a : A) :
    ((ModuleCat.restrictScalars (algebraMap R A)).obj M) →ₗ[R]
      ((ModuleCat.restrictScalars (algebraMap R A)).obj M) where
  toFun m := (a • (m : M) : M)
  map_add' x y := smul_add a (x : M) (y : M)
  map_smul' r x := by
    change a • (algebraMap R A r • (x : M)) = algebraMap R A r • (a • (x : M))
    rw [← mul_smul, ← Algebra.commutes, mul_smul]

noncomputable def actionAlgHom (M : ModuleCat.{u} A) :
    (K ⊗[R] A) →ₐ[K]
      Module.End K (K ⊗[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj M)) :=
  Algebra.TensorProduct.lift
    (Algebra.ofId K _)
    { toFun := fun a => LinearMap.baseChange K (aMul M a)
      map_one' := by
        ext m; exact congrArg ((1 : K) ⊗ₜ[R] ·) (one_smul A (m : M))
      map_mul' := fun a b => by
        ext m; exact congrArg ((1 : K) ⊗ₜ[R] ·) (mul_smul a b (m : M))
      map_zero' := by
        ext m; simp [aMul]
      map_add' := fun a b => by
        ext m
        change (1 : K) ⊗ₜ[R] (aMul M (a + b) m) =
          (1 : K) ⊗ₜ[R] (aMul M a m) + (1 : K) ⊗ₜ[R] (aMul M b m)
        rw [← TensorProduct.tmul_add]
        exact congrArg ((1 : K) ⊗ₜ[R] ·) (add_smul a b (m : M))
      commutes' := fun r => by
        apply LinearMap.ext; intro z
        refine TensorProduct.induction_on z (by simp) (fun k m => ?_)
          (fun _ _ hx hy => by rw [map_add, map_add, hx, hy])
        rw [LinearMap.baseChange_tmul]
        have hrhs : (algebraMap R (Module.End K
            (K ⊗[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj M))) r) (k ⊗ₜ[R] m) =
            algebraMap R K r • (k ⊗ₜ[R] m) := by
          rw [IsScalarTower.algebraMap_apply R K (Module.End K _),
            Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
        rw [hrhs]
        have hrm : aMul M (algebraMap R A r) m = r • m := rfl
        rw [hrm, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
          smul_eq_mul] }
    (fun k _ => Algebra.commutes k _)

noncomputable instance instModuleKA (M : ModuleCat.{u} A) :
    Module (K ⊗[R] A) (ExtCarrier R K A M) where
  smul u x := ⟨actionAlgHom M u x.val⟩
  one_smul x := congrArg mk (by rw [map_one]; rfl)
  mul_smul u v x := congrArg mk (by rw [map_mul]; rfl)
  smul_zero u := congrArg mk (map_zero _)
  smul_add u x y := congrArg mk (map_add _ x.val y.val)
  add_smul u v x := congrArg mk (by rw [map_add]; rfl)
  zero_smul x := congrArg mk (by rw [map_zero]; rfl)

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
lemma tmul_smul_mk (M : ModuleCat.{u} A) (k₁ k₂ : K) (a : A)
    (m : (ModuleCat.restrictScalars (algebraMap R A)).obj M) :
    (k₁ ⊗ₜ[R] a : K ⊗[R] A) • (⟨k₂ ⊗ₜ[R] m⟩ : ExtCarrier R K A M) =
      ⟨(k₁ * k₂) ⊗ₜ[R] (aMul M a m)⟩ := by
  apply congrArg mk
  have hl : actionAlgHom M (k₁ ⊗ₜ[R] a) =
      Algebra.ofId K _ k₁ * LinearMap.baseChange K (aMul M a) :=
    Algebra.TensorProduct.lift_tmul _ _ _ k₁ a
  change (actionAlgHom M (k₁ ⊗ₜ[R] a)) (k₂ ⊗ₜ[R] m) = _
  rw [hl, Module.End.mul_apply, LinearMap.baseChange_tmul]
  change (algebraMap K (Module.End K _) k₁) (k₂ ⊗ₜ[R] aMul M a m) = _
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
    TensorProduct.smul_tmul', smul_eq_mul]

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
lemma finite_of_finite (M : ModuleCat.{u} A) [hM : Module.Finite A M] :
    Module.Finite (K ⊗[R] A) (ExtCarrier R K A M) := by
  classical
  obtain ⟨s, hs⟩ := hM.fg_top
  let MR := (ModuleCat.restrictScalars (algebraMap R A)).obj M
  let ofR : M → MR := fun x => x
  let gen : Finset (ExtCarrier R K A M) :=
    s.image (fun m : M => (⟨(1 : K) ⊗ₜ[R] ofR m⟩ : ExtCarrier R K A M))
  let SP : Submodule (K ⊗[R] A) (ExtCarrier R K A M) :=
    Submodule.span (K ⊗[R] A) (gen : Set (ExtCarrier R K A M))
  refine ⟨⟨gen, eq_top_iff.2 (fun z _ => ?_)⟩⟩
  rcases z with ⟨zv⟩
  change (⟨zv⟩ : ExtCarrier R K A M) ∈ SP
  refine TensorProduct.induction_on zv (SP.zero_mem) (fun k m => ?_)
    (fun _ _ hx hy => SP.add_mem hx hy)
  have hspan : ∀ (x : M), x ∈ Submodule.span A (s : Set M) →
      (⟨k ⊗ₜ[R] ofR x⟩ : ExtCarrier R K A M) ∈ SP := by
    intro x hx
    refine Submodule.span_induction
      (p := fun (y : M) _ => (⟨k ⊗ₜ[R] ofR y⟩ : ExtCarrier R K A M) ∈ SP)
      (fun y hy => ?_) ?_ (fun y₁ y₂ _ _ h₁ h₂ => ?_) (fun a y _ hy => ?_) hx
    · have hmem : (⟨(1 : K) ⊗ₜ[R] ofR y⟩ : ExtCarrier R K A M) ∈
          (gen : Set (ExtCarrier R K A M)) :=
        Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)
      have hsm := SP.smul_mem (k ⊗ₜ[R] (1 : A)) (Submodule.subset_span hmem)
      rw [tmul_smul_mk M k (1 : K) (1 : A) (ofR y), mul_one] at hsm
      have h1 : aMul (R := R) M 1 (ofR y) = ofR y :=
        @one_smul A (M : Type u) _ _ y
      rwa [h1] at hsm
    · have h0 : (⟨k ⊗ₜ[R] ofR 0⟩ : ExtCarrier R K A M) = 0 :=
        congrArg mk (TensorProduct.tmul_zero MR k)
      rw [h0]; exact SP.zero_mem
    · have hadd : (⟨k ⊗ₜ[R] ofR (y₁ + y₂)⟩ : ExtCarrier R K A M) =
          ⟨k ⊗ₜ[R] ofR y₁⟩ + ⟨k ⊗ₜ[R] ofR y₂⟩ :=
        congrArg mk (TensorProduct.tmul_add k (ofR y₁) (ofR y₂))
      rw [hadd]; exact SP.add_mem h₁ h₂
    · have hsm := SP.smul_mem ((1 : K) ⊗ₜ[R] a) hy
      rw [tmul_smul_mk M (1 : K) k a (ofR y), one_mul] at hsm
      exact hsm
  exact hspan (m : M) (hs ▸ Submodule.mem_top)

noncomputable def mapLin {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    ExtCarrier R K A M →ₗ[K ⊗[R] A] ExtCarrier R K A N where
  toFun x := ⟨LinearMap.baseChange K ((ModuleCat.restrictScalars (algebraMap R A)).map f).hom x.val⟩
  map_add' x y := congrArg mk (map_add _ x.val y.val)
  map_smul' u x := by
    rcases x with ⟨xv⟩
    dsimp
    refine TensorProduct.induction_on u ?_ (fun k₁ a => ?_) (fun p q hp hq => ?_)
    · rw [zero_smul]
      exact congrArg mk (by simp)
    · refine TensorProduct.induction_on xv ?_ (fun k₂ m => ?_) (fun p q hp hq => ?_)
      · change mk (LinearMap.baseChange K _ (((k₁ ⊗ₜ[R] a : K ⊗[R] A) • (0 : ExtCarrier R K A M)).val)) =
          (k₁ ⊗ₜ[R] a : K ⊗[R] A) • (⟨LinearMap.baseChange K _ 0⟩ : ExtCarrier R K A N)
        simp only [smul_zero, map_zero, zero_val]
        rfl
      · change mk (LinearMap.baseChange K _ (((k₁ ⊗ₜ[R] a : K ⊗[R] A) • (⟨k₂ ⊗ₜ[R] m⟩ : ExtCarrier R K A M)).val)) =
          (k₁ ⊗ₜ[R] a : K ⊗[R] A) • (⟨LinearMap.baseChange K _ (k₂ ⊗ₜ[R] m)⟩ : ExtCarrier R K A N)
        rw [tmul_smul_mk, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, tmul_smul_mk]
        exact congrArg (fun t => mk ((k₁ * k₂) ⊗ₜ[R] t)) (f.hom.map_smul a (m : M))
      · have h1 : (⟨p + q⟩ : ExtCarrier R K A M) = ⟨p⟩ + ⟨q⟩ := rfl
        have h2 : (⟨LinearMap.baseChange K ((ModuleCat.restrictScalars (algebraMap R A)).map f).hom (p + q)⟩ :
            ExtCarrier R K A N) = ⟨LinearMap.baseChange K _ p⟩ + ⟨LinearMap.baseChange K _ q⟩ :=
          congrArg mk (map_add _ p q)
        change mk (LinearMap.baseChange K _ (((k₁ ⊗ₜ[R] a : K ⊗[R] A) • (⟨p⟩ + ⟨q⟩ : ExtCarrier R K A M)).val)) = _
        rw [smul_add, add_val, map_add, h2, smul_add]
        exact congrArg₂ (· + ·) hp hq
    · change mk (LinearMap.baseChange K _ ((((p + q : K ⊗[R] A) • (⟨xv⟩ : ExtCarrier R K A M))).val)) =
        (p + q) • _
      rw [add_smul, add_val, map_add, add_smul]
      exact congrArg₂ (· + ·) hp hq

end ExtCarrier

noncomputable def scalarExtMod : LatticeCat R A ⥤ FGModuleCat.{u} (K ⊗[R] A) where
  obj M := ⟨ModuleCat.of (K ⊗[R] A) (ExtCarrier R K A M.obj),
    letI := M.property.1; ExtCarrier.finite_of_finite M.obj⟩
  map f := ObjectProperty.homMk (ModuleCat.ofHom (ExtCarrier.mapLin f.hom))
  map_id M := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun z => by
    change ExtCarrier R K A M.obj at z; rcases z with ⟨zv⟩
    exact congrArg ExtCarrier.mk (TensorProduct.induction_on zv (map_zero _) (fun _ _ => rfl)
      (fun u v hx hy => by
        exact (map_add (LinearMap.baseChange K
          ((ModuleCat.restrictScalars (algebraMap R A)).map (𝟙 M.obj)).hom) u v).trans
          (congrArg₂ (· + ·) hx hy))))))
  map_comp {M N P} f g := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun z => by
    change ExtCarrier R K A M.obj at z; rcases z with ⟨zv⟩
    let Lfg := LinearMap.baseChange K
      ((ModuleCat.restrictScalars (algebraMap R A)).map (f.hom ≫ g.hom)).hom
    let Lf := LinearMap.baseChange K
      ((ModuleCat.restrictScalars (algebraMap R A)).map f.hom).hom
    let Lg := LinearMap.baseChange K
      ((ModuleCat.restrictScalars (algebraMap R A)).map g.hom).hom
    exact congrArg ExtCarrier.mk (TensorProduct.induction_on zv
      (by change Lfg 0 = Lg (Lf 0); simp)
      (fun _ _ => rfl)
      (fun u v hx hy => by
        change Lfg (u + v) = Lg (Lf (u + v))
        rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hx hy)))))

instance scalarExtMod_additive : (scalarExtMod R K A).Additive where
  map_add {M _} f g := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun z => by
    change ExtCarrier R K A M.obj at z; rcases z with ⟨zv⟩
    let Lfg := LinearMap.baseChange K
      ((ModuleCat.restrictScalars (algebraMap R A)).map (f.hom + g.hom)).hom
    let Lf := LinearMap.baseChange K
      ((ModuleCat.restrictScalars (algebraMap R A)).map f.hom).hom
    let Lg := LinearMap.baseChange K
      ((ModuleCat.restrictScalars (algebraMap R A)).map g.hom).hom
    exact congrArg ExtCarrier.mk (TensorProduct.induction_on zv
      (by change Lfg 0 = Lf 0 + Lg 0; simp)
      (fun k _ => TensorProduct.tmul_add k _ _)
      (fun u v hx hy => by
        change Lfg (u + v) = Lf (u + v) + Lg (u + v)
        rw [map_add, map_add, map_add, add_add_add_comm]
        exact congrArg₂ (· + ·) hx hy)))))

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
lemma scalarExtMod_map_smul {M N : LatticeCat R A} (r : R) (f : M ⟶ N) :
    (scalarExtMod R K A).map (r • f) = (algebraMap R K r) • (scalarExtMod R K A).map f := by
  apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  change ExtCarrier R K A M.obj at z; rcases z with ⟨z⟩
  let h1 : ExtCarrier R K A M.obj →ₗ[K ⊗[R] A] ExtCarrier R K A N.obj :=
    ((scalarExtMod R K A).map (r • f)).hom.hom
  let h2 : ExtCarrier R K A M.obj →ₗ[K ⊗[R] A] ExtCarrier R K A N.obj :=
    ((algebraMap R K r) • (scalarExtMod R K A).map f).hom.hom
  change h1 ⟨z⟩ = h2 ⟨z⟩
  refine TensorProduct.induction_on z
    (by change h1 0 = h2 0; simp)
    (fun k m => ?_)
    (fun u v hu hv => by
      change h1 (⟨u⟩ + ⟨v⟩) = h2 (⟨u⟩ + ⟨v⟩)
      rw [map_add, map_add]; exact congrArg₂ (· + ·) hu hv)
  have halg : algebraMap K (K ⊗[R] A) (algebraMap R K r) = algebraMap R K r ⊗ₜ[R] (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change (⟨k ⊗ₜ[R] (r • ((ModuleCat.restrictScalars (algebraMap R A)).map f.hom).hom m)⟩ :
      ExtCarrier R K A N.obj) =
    (algebraMap K (K ⊗[R] A) (algebraMap R K r)) •
      (⟨k ⊗ₜ[R] (((ModuleCat.restrictScalars (algebraMap R A)).map f.hom).hom m)⟩ :
        ExtCarrier R K A N.obj)
  rw [halg, ExtCarrier.tmul_smul_mk]
  apply congrArg ExtCarrier.mk
  have h1' : ExtCarrier.aMul N.obj 1
      (((ModuleCat.restrictScalars (algebraMap R A)).map f.hom).hom m) =
      ((ModuleCat.restrictScalars (algebraMap R A)).map f.hom).hom m := one_smul A _
  rw [h1', ← TensorProduct.smul_tmul, Algebra.smul_def]

omit [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma exists_common_denom {M : ModuleCat.{u} A}
    (z : K ⊗[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj M)) :
    ∃ (s : R) (_ : s ≠ 0) (m : (ModuleCat.restrictScalars (algebraMap R A)).obj M),
      z = (algebraMap R K s)⁻¹ ⊗ₜ[R] m := by
  refine TensorProduct.induction_on z ⟨1, one_ne_zero, 0, by simp⟩ (fun k m => ?_) ?_
  · obtain ⟨r, s, hsM, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    refine ⟨s, mem_nonZeroDivisors_iff_ne_zero.1 hsM, r • m, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, div_eq_mul_inv, mul_comm]
  · rintro _ _ ⟨s₁, hs₁, m₁, rfl⟩ ⟨s₂, hs₂, m₂, rfl⟩
    refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, s₂ • m₁ + s₁ • m₂, ?_⟩
    have h₁ : algebraMap R K s₁ ≠ 0 :=
      fun h => hs₁ ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h)
    have h₂ : algebraMap R K s₂ ≠ 0 :=
      fun h => hs₂ ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h)
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      map_mul, mul_inv, Algebra.smul_def, Algebra.smul_def]
    congr 1 <;> field_simp

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma one_tmul_eq_zero_iff {M : LatticeCat R A}
    (m : (ModuleCat.restrictScalars (algebraMap R A)).obj M.obj) :
    ((1 : K) ⊗ₜ[R] m : K ⊗[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj M.obj)) = 0 ↔
      m = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, TensorProduct.tmul_zero]⟩
  have : Module.Free R ((ModuleCat.restrictScalars (algebraMap R A)).obj M.obj) := M.property.2
  let b := Module.Free.chooseBasis R ((ModuleCat.restrictScalars (algebraMap R A)).obj M.obj)
  apply b.ext_elem
  intro i
  let φ : K ⊗[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj M.obj) →ₗ[K] K :=
    LinearMap.liftBaseChange K ((Algebra.linearMap R K).comp (b.coord i))
  have hφ : φ ((1 : K) ⊗ₜ[R] m) = 0 := by rw [h, map_zero]
  have hval : φ ((1 : K) ⊗ₜ[R] m) = algebraMap R K (b.repr m i) := by
    simp [φ, Module.Basis.coord_apply]
  rw [hval] at hφ
  rw [map_zero]
  exact (injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) (b.repr m i) hφ

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma inv_tmul_eq_zero_iff {M : LatticeCat R A} {s : R} (hs : s ≠ 0)
    (m : (ModuleCat.restrictScalars (algebraMap R A)).obj M.obj) :
    ((algebraMap R K s)⁻¹ ⊗ₜ[R] m :
        K ⊗[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj M.obj)) = 0 ↔ m = 0 := by
  have hsK : algebraMap R K s ≠ 0 :=
    fun h => hs ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h)
  refine ⟨fun h => ?_, fun h => by rw [h, TensorProduct.tmul_zero]⟩
  have h1 := congrArg (algebraMap R K s • ·) h
  rw [smul_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_inv_cancel₀ hsK] at h1
  exact (one_tmul_eq_zero_iff R K A m).1 h1

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma scalarExtMod_faithful : (scalarExtMod R K A).Faithful where
  map_injective {M N} u v huv := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
    have h1 : (ExtCarrier.mapLin (K := K) u.hom
        ⟨(1 : K) ⊗ₜ[R] (m : (ModuleCat.restrictScalars (algebraMap R A)).obj M.obj)⟩).val =
      (ExtCarrier.mapLin (K := K) v.hom
        ⟨(1 : K) ⊗ₜ[R] (m : (ModuleCat.restrictScalars (algebraMap R A)).obj M.obj)⟩).val := by
      have hc : (scalarExtMod R K A).map u = (scalarExtMod R K A).map v := huv
      exact congrArg ExtCarrier.val (ConcreteCategory.congr_hom
        ((ModuleCat.isFG (K ⊗[R] A)).ι.congr_map hc) _)
    change ((1 : K) ⊗ₜ[R] (u.hom m : (ModuleCat.restrictScalars (algebraMap R A)).obj N.obj)) =
      ((1 : K) ⊗ₜ[R] (v.hom m : (ModuleCat.restrictScalars (algebraMap R A)).obj N.obj)) at h1
    have hsub : ((1 : K) ⊗ₜ[R]
        ((u.hom m - v.hom m : N.obj) : (ModuleCat.restrictScalars (algebraMap R A)).obj N.obj)) = 0 := by
      rw [show ((u.hom m - v.hom m : N.obj) : (ModuleCat.restrictScalars (algebraMap R A)).obj N.obj) =
        (u.hom m : _) - (v.hom m : _) from rfl, TensorProduct.tmul_sub, sub_eq_zero]
      exact h1
    exact sub_eq_zero.1 ((one_tmul_eq_zero_iff R K A _).1 hsub)

lemma fgMod_exact_iff {S : Type u} [Ring S] [IsNoetherianRing S]
    (SC : ShortComplex (FGModuleCat.{u} S)) :
    SC.Exact ↔ ∀ x : SC.X₂.obj, SC.g.hom x = 0 → ∃ y : SC.X₁.obj, SC.f.hom y = x := by
  let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
  rw [(SC.exact_map_iff_of_faithful F).symm, ShortComplex.moduleCat_exact_iff]
  rfl

omit [IsPrincipalIdealRing R] [Module.Free R A] in
lemma extComplex_exactAt_iff (W : CochainComplex (LatticeCat R A) ℤ) (n : ℤ) :
    (letI : IsNoetherianRing (K ⊗[R] A) := IsNoetherianRing.of_finite K (K ⊗[R] A)
     (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W).ExactAt n) ↔
      ∀ x : (W.X n).obj, (W.d n (n + 1)).hom x = 0 →
        ∃ (s : R) (_ : s ≠ 0) (y : (W.X (n - 1)).obj),
          (W.d (n - 1) n).hom y = algebraMap R A s • x := by
  have : IsNoetherianRing (K ⊗[R] A) := IsNoetherianRing.of_finite K (K ⊗[R] A)
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp), fgMod_exact_iff]
  let MR : ∀ m : ℤ, ModuleCat.{u} R := fun m =>
    (ModuleCat.restrictScalars (algebraMap R A)).obj (W.X m).obj
  constructor
  · intro hex x hx
    have h1 : (ExtCarrier.mapLin (R := R) (K := K) (W.d n (n + 1)).hom
        ⟨(1 : K) ⊗ₜ[R] (x : MR n)⟩) = 0 := by
      apply congrArg ExtCarrier.mk
      change (1 : K) ⊗ₜ[R] ((W.d n (n + 1)).hom x : MR (n + 1)) = 0
      rw [hx]; exact TensorProduct.tmul_zero _ (1 : K)
    obtain ⟨z0, hz⟩ := hex (⟨(1 : K) ⊗ₜ[R] (x : MR n)⟩ : ExtCarrier R K A (W.X n).obj) h1
    change ExtCarrier R K A (W.X (n - 1)).obj at z0; rcases z0 with ⟨zv⟩
    obtain ⟨s, hs, y, rfl⟩ := exists_common_denom R K A zv
    have hsK : algebraMap R K s ≠ 0 :=
      fun h => hs ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h)
    have h2 : ((algebraMap R K s)⁻¹ ⊗ₜ[R] ((W.d (n - 1) n).hom y : MR n) : K ⊗[R] MR n) =
        (1 : K) ⊗ₜ[R] (x : MR n) := congrArg ExtCarrier.val hz
    have h3 : ((1 : K) ⊗ₜ[R] ((W.d (n - 1) n).hom y : MR n) : K ⊗[R] MR n) =
        (1 : K) ⊗ₜ[R] (s • (x : MR n)) := by
      have hc := congrArg ((algebraMap R K s) • ·) h2
      have hl : (algebraMap R K s) •
          ((algebraMap R K s)⁻¹ ⊗ₜ[R] ((W.d (n - 1) n).hom y : MR n) : K ⊗[R] MR n) =
          (1 : K) ⊗ₜ[R] ((W.d (n - 1) n).hom y : MR n) := by
        have ht := TensorProduct.smul_tmul' (R := R) (algebraMap R K s) (algebraMap R K s)⁻¹
          ((W.d (n - 1) n).hom y : MR n)
        rw [smul_eq_mul, mul_inv_cancel₀ hsK] at ht; exact ht
      have hr : (algebraMap R K s) • ((1 : K) ⊗ₜ[R] (x : MR n) : K ⊗[R] MR n) =
          (1 : K) ⊗ₜ[R] (s • (x : MR n)) := by
        have ht := TensorProduct.smul_tmul' (R := R) (algebraMap R K s) (1 : K) (x : MR n)
        have hs1 : algebraMap R K s • (1 : K) = s • (1 : K) := by
          rw [smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]
        rw [hs1, TensorProduct.smul_tmul s (1 : K) (x : MR n)] at ht
        exact ht
      exact hl.symm.trans (hc.trans hr)
    have h4 : ((1 : K) ⊗ₜ[R] (((W.d (n - 1) n).hom y : MR n) - s • (x : MR n)) :
        K ⊗[R] MR n) = 0 :=
      (TensorProduct.tmul_sub (R := R) (1 : K)
        ((W.d (n - 1) n).hom y : MR n) (s • (x : MR n))).trans (sub_eq_zero.2 h3)
    exact ⟨s, hs, y, sub_eq_zero.1 ((one_tmul_eq_zero_iff R K A _).1 h4)⟩
  · intro hex z0 hz
    change ExtCarrier R K A (W.X n).obj at z0; rcases z0 with ⟨zv⟩
    obtain ⟨s, hs, x, rfl⟩ := exists_common_denom R K A zv
    have hx0 : (W.d n (n + 1)).hom x = 0 :=
      (inv_tmul_eq_zero_iff R K A hs _).1 (congrArg ExtCarrier.val hz)
    obtain ⟨t, ht, y, hy⟩ := hex x hx0
    have hsK : algebraMap R K s ≠ 0 :=
      fun h => hs ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h)
    have htK : algebraMap R K t ≠ 0 :=
      fun h => ht ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h)
    refine ⟨(⟨(algebraMap R K (s * t))⁻¹ ⊗ₜ[R] (y : MR (n - 1))⟩ :
        ExtCarrier R K A (W.X (n - 1)).obj), congrArg ExtCarrier.mk ?_⟩
    change ((algebraMap R K (s * t))⁻¹ ⊗ₜ[R] ((W.d (n - 1) n).hom y : MR n) : K ⊗[R] MR n) =
      (algebraMap R K s)⁻¹ ⊗ₜ[R] (x : MR n)
    have hy' : ((W.d (n - 1) n).hom y : MR n) = t • (x : MR n) := hy
    rw [hy', ← TensorProduct.smul_tmul t _ (x : MR n), map_mul, mul_inv, Algebra.smul_def]
    congr 1; field_simp

omit [IsPrincipalIdealRing R] [Module.Free R A] in
lemma extComplex_exactAt_of_modComplex {W : CochainComplex (LatticeCat R A) ℤ} {n : ℤ}
    (hex : (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj W).ExactAt n) :
    (letI : IsNoetherianRing (K ⊗[R] A) := IsNoetherianRing.of_finite K (K ⊗[R] A)
     (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W).ExactAt n) := by
  rw [extComplex_exactAt_iff]
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  intro x hx
  obtain ⟨y, hy⟩ := hex x hx
  exact ⟨1, one_ne_zero, y, by rw [map_one, one_smul]; exact hy⟩

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
lemma ksmul_fgMod {M N : FGModuleCat.{u} (K ⊗[R] A)} (k : K) (φ : M ⟶ N)
    (x : M.obj) : (k • φ).hom.hom x = (k ⊗ₜ[R] (1 : A) : K ⊗[R] A) • φ.hom.hom x := by
  have halg : algebraMap K (K ⊗[R] A) k = k ⊗ₜ[R] (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change algebraMap K (K ⊗[R] A) k • φ.hom.hom x = _
  rw [halg]

omit [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma clear_denom_hom {M N : LatticeCat R A}
    (φ : (scalarExtMod R K A).obj M ⟶ (scalarExtMod R K A).obj N) :
    ∃ (s : R) (_ : s ≠ 0) (f : M ⟶ N),
      (scalarExtMod R K A).map f = (algebraMap R K s) • φ := by
  classical
  have : Module.Finite A M.obj := M.property.1
  obtain ⟨gen, hgen⟩ := (Module.Finite.fg_top (R := A) (M := M.obj))
  let MR := (ModuleCat.restrictScalars (algebraMap R A)).obj M.obj
  let NR := (ModuleCat.restrictScalars (algebraMap R A)).obj N.obj
  let ψ : ExtCarrier R K A M.obj →ₗ[K ⊗[R] A] ExtCarrier R K A N.obj := φ.hom.hom
  have hpt : ∀ x : M.obj, ∃ s : R, s ≠ 0 ∧ ∃ n : N.obj,
      (algebraMap R K s ⊗ₜ[R] (1 : A) : K ⊗[R] A) •
        (ψ (⟨(1 : K) ⊗ₜ[R] (x : MR)⟩ : ExtCarrier R K A M.obj)) =
        (⟨(1 : K) ⊗ₜ[R] (n : NR)⟩ : ExtCarrier R K A N.obj) := by
    intro x
    obtain ⟨s, hs, n, hn⟩ := exists_common_denom R K A
      (ψ (⟨(1 : K) ⊗ₜ[R] (x : MR)⟩ : ExtCarrier R K A M.obj)).val
    have hsK : algebraMap R K s ≠ 0 :=
      fun h => hs ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h)
    refine ⟨s, hs, n, ?_⟩
    have hmk : ψ ⟨(1 : K) ⊗ₜ[R] (x : MR)⟩ = ⟨(algebraMap R K s)⁻¹ ⊗ₜ[R] n⟩ :=
      congrArg ExtCarrier.mk hn
    rw [hmk, ExtCarrier.tmul_smul_mk, mul_inv_cancel₀ hsK]
    exact congrArg (fun t => ExtCarrier.mk ((1 : K) ⊗ₜ[R] t)) (one_smul A (n : N.obj))
  choose sF hsF nF hnF using hpt
  let s : R := ∏ x ∈ gen, sF x
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x _ => hsF x)
  have hall : ∀ x : M.obj, ∃ n : N.obj,
      (algebraMap R K s ⊗ₜ[R] (1 : A) : K ⊗[R] A) •
        (ψ ⟨(1 : K) ⊗ₜ[R] (x : MR)⟩) =
        (⟨(1 : K) ⊗ₜ[R] (n : NR)⟩ : ExtCarrier R K A N.obj) := by
    intro x
    have hx : x ∈ Submodule.span A (gen : Set M.obj) := hgen ▸ Submodule.mem_top
    refine Submodule.span_induction (fun g hg => ?_) ?_ (fun u v _ _ hu hv => ?_)
      (fun a u _ hu => ?_) hx
    · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem sF hg
      refine ⟨algebraMap R A q • nF g, ?_⟩
      have hmul : (algebraMap R K s ⊗ₜ[R] (1 : A) : K ⊗[R] A) =
          (algebraMap R K q ⊗ₜ[R] (1 : A)) * (algebraMap R K (sF g) ⊗ₜ[R] (1 : A)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul, mul_comm, ← hq]
      rw [hmul, mul_smul, hnF g, ExtCarrier.tmul_smul_mk N.obj _ _ _ (nF g : NR), mul_one]
      apply congrArg ExtCarrier.mk
      have h1 : ExtCarrier.aMul (R := R) N.obj 1 (nF g : NR) = (nF g : NR) := one_smul A (nF g)
      rw [h1]
      have hq' : ((algebraMap R A q • nF g : N.obj) : NR) = q • (nF g : NR) := rfl
      have hst := (TensorProduct.smul_tmul (R := R) q (1 : K) (nF g : NR)).symm
      rw [Algebra.smul_def, mul_one] at hst
      exact hst.symm.trans (congrArg ((1 : K) ⊗ₜ[R] ·) hq'.symm)
    · refine ⟨0, ?_⟩
      have h0 : (⟨(1 : K) ⊗ₜ[R] ((0 : M.obj) : MR)⟩ : ExtCarrier R K A M.obj) = 0 :=
        congrArg ExtCarrier.mk (TensorProduct.tmul_zero _ (1 : K))
      have h0' : (⟨(1 : K) ⊗ₜ[R] ((0 : N.obj) : NR)⟩ : ExtCarrier R K A N.obj) = 0 :=
        congrArg ExtCarrier.mk (TensorProduct.tmul_zero _ (1 : K))
      rw [h0, h0', map_zero, smul_zero]
    · obtain ⟨nu, hnu⟩ := hu; obtain ⟨nv, hnv⟩ := hv
      refine ⟨nu + nv, ?_⟩
      have h1 : (⟨(1 : K) ⊗ₜ[R] ((u + v : M.obj) : MR)⟩ : ExtCarrier R K A M.obj) =
          ⟨(1 : K) ⊗ₜ[R] (u : MR)⟩ + ⟨(1 : K) ⊗ₜ[R] (v : MR)⟩ :=
        congrArg ExtCarrier.mk (TensorProduct.tmul_add (1 : K) (u : MR) (v : MR))
      have h2 : (⟨(1 : K) ⊗ₜ[R] ((nu + nv : N.obj) : NR)⟩ : ExtCarrier R K A N.obj) =
          ⟨(1 : K) ⊗ₜ[R] (nu : NR)⟩ + ⟨(1 : K) ⊗ₜ[R] (nv : NR)⟩ :=
        congrArg ExtCarrier.mk (TensorProduct.tmul_add (1 : K) (nu : NR) (nv : NR))
      rw [h1, map_add, smul_add, hnu, hnv, h2]
    · obtain ⟨nu, hnu⟩ := hu
      refine ⟨a • nu, ?_⟩
      have hau : (⟨(1 : K) ⊗ₜ[R] ((a • u : M.obj) : MR)⟩ : ExtCarrier R K A M.obj) =
          ((1 : K) ⊗ₜ[R] a : K ⊗[R] A) • ⟨(1 : K) ⊗ₜ[R] (u : MR)⟩ := by
        rw [ExtCarrier.tmul_smul_mk M.obj _ _ _ (u : MR), one_mul]; rfl
      have hcomm : (algebraMap R K s ⊗ₜ[R] (1 : A) : K ⊗[R] A) * ((1 : K) ⊗ₜ[R] a) =
          ((1 : K) ⊗ₜ[R] a) * (algebraMap R K s ⊗ₜ[R] (1 : A)) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hau, map_smul, ← mul_smul, hcomm, mul_smul, hnu,
        ExtCarrier.tmul_smul_mk N.obj _ _ _ (nu : NR), one_mul]
      rfl
  choose fFun hfFun using hall
  have huniq : ∀ {n₁ n₂ : N.obj},
      (⟨(1 : K) ⊗ₜ[R] (n₁ : NR)⟩ : ExtCarrier R K A N.obj) = ⟨(1 : K) ⊗ₜ[R] (n₂ : NR)⟩ →
        n₁ = n₂ := by
    intro n₁ n₂ h
    have hsub : ((1 : K) ⊗ₜ[R] ((n₁ - n₂ : N.obj) : NR) : K ⊗[R] NR) = 0 := by
      have hts : ((1 : K) ⊗ₜ[R] ((n₁ : NR) - (n₂ : NR)) : K ⊗[R] NR) =
          (1 : K) ⊗ₜ[R] (n₁ : NR) - (1 : K) ⊗ₜ[R] (n₂ : NR) :=
        TensorProduct.tmul_sub (1 : K) (n₁ : NR) (n₂ : NR)
      exact hts.trans (sub_eq_zero.2 (congrArg ExtCarrier.val h))
    exact sub_eq_zero.1 ((one_tmul_eq_zero_iff R K A _).1 hsub)
  let fLin : M.obj →ₗ[A] N.obj :=
    { toFun := fFun
      map_add' := fun u v => huniq (by
        have h1 : (⟨(1 : K) ⊗ₜ[R] ((u + v : M.obj) : MR)⟩ : ExtCarrier R K A M.obj) =
            ⟨(1 : K) ⊗ₜ[R] (u : MR)⟩ + ⟨(1 : K) ⊗ₜ[R] (v : MR)⟩ :=
          congrArg ExtCarrier.mk (TensorProduct.tmul_add (1 : K) (u : MR) (v : MR))
        have h2 : (⟨(1 : K) ⊗ₜ[R] ((fFun u + fFun v : N.obj) : NR)⟩ : ExtCarrier R K A N.obj) =
            ⟨(1 : K) ⊗ₜ[R] (fFun u : NR)⟩ + ⟨(1 : K) ⊗ₜ[R] (fFun v : NR)⟩ :=
          congrArg ExtCarrier.mk (TensorProduct.tmul_add (1 : K) (fFun u : NR) (fFun v : NR))
        rw [← hfFun (u + v), h1, map_add, smul_add, hfFun u, hfFun v, h2])
      map_smul' := fun a u => huniq (by
        dsimp
        have hau : (⟨(1 : K) ⊗ₜ[R] ((a • u : M.obj) : MR)⟩ : ExtCarrier R K A M.obj) =
            ((1 : K) ⊗ₜ[R] a : K ⊗[R] A) • ⟨(1 : K) ⊗ₜ[R] (u : MR)⟩ := by
          rw [ExtCarrier.tmul_smul_mk M.obj _ _ _ (u : MR), one_mul]; rfl
        have han : (⟨(1 : K) ⊗ₜ[R] ((a • fFun u : N.obj) : NR)⟩ : ExtCarrier R K A N.obj) =
            ((1 : K) ⊗ₜ[R] a : K ⊗[R] A) • ⟨(1 : K) ⊗ₜ[R] (fFun u : NR)⟩ := by
          rw [ExtCarrier.tmul_smul_mk N.obj _ _ _ (fFun u : NR), one_mul]; rfl
        have hcomm : (algebraMap R K s ⊗ₜ[R] (1 : A) : K ⊗[R] A) * ((1 : K) ⊗ₜ[R] a) =
            ((1 : K) ⊗ₜ[R] a) * (algebraMap R K s ⊗ₜ[R] (1 : A)) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [← hfFun (a • u), hau, map_smul, ← mul_smul, hcomm, mul_smul, hfFun u, han]) }
  refine ⟨s, hs, ObjectProperty.homMk (ModuleCat.ofHom fLin), ?_⟩
  apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z0
  change ExtCarrier R K A M.obj at z0; rcases z0 with ⟨z⟩
  let g1 : ExtCarrier R K A M.obj →ₗ[K ⊗[R] A] ExtCarrier R K A N.obj :=
    ExtCarrier.mapLin (ModuleCat.ofHom fLin)
  let g2 : ExtCarrier R K A M.obj →ₗ[K ⊗[R] A] ExtCarrier R K A N.obj :=
    (algebraMap R K s • φ).hom.hom
  change g1 ⟨z⟩ = g2 ⟨z⟩
  refine TensorProduct.induction_on z
    (by change g1 0 = g2 0; simp)
    (fun k m => ?_)
    (fun u v hu hv => by
      change g1 (⟨u⟩ + ⟨v⟩) = g2 (⟨u⟩ + ⟨v⟩)
      rw [map_add, map_add]; exact congrArg₂ (· + ·) hu hv)
  have hks := ksmul_fgMod R K A (algebraMap R K s) φ
    (⟨k ⊗ₜ[R] m⟩ : ((scalarExtMod R K A).obj M).obj)
  change g1 ⟨k ⊗ₜ[R] m⟩ = g2 ⟨k ⊗ₜ[R] m⟩
  rw [show g2 ⟨k ⊗ₜ[R] m⟩ = (algebraMap R K s ⊗ₜ[R] (1 : A) : K ⊗[R] A) • ψ ⟨k ⊗ₜ[R] m⟩ from hks]
  have hkm : (⟨k ⊗ₜ[R] m⟩ : ExtCarrier R K A M.obj) =
      (k ⊗ₜ[R] (1 : A) : K ⊗[R] A) • ⟨(1 : K) ⊗ₜ[R] m⟩ := by
    rw [ExtCarrier.tmul_smul_mk, mul_one]
    exact congrArg (fun t => ExtCarrier.mk (k ⊗ₜ[R] t)) (one_smul A (m : M.obj)).symm
  have hcomm : (algebraMap R K s ⊗ₜ[R] (1 : A) : K ⊗[R] A) * (k ⊗ₜ[R] (1 : A)) =
      (k ⊗ₜ[R] (1 : A)) * (algebraMap R K s ⊗ₜ[R] (1 : A)) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
  rw [hkm, map_smul g1, map_smul ψ, ← mul_smul, hcomm, mul_smul, hfFun m,
    ExtCarrier.tmul_smul_mk N.obj _ _ _ (fFun m : NR), mul_one]
  have h1f : ExtCarrier.aMul (R := R) N.obj 1 (fFun m : NR) = (fFun m : NR) :=
    one_smul A (fFun m)
  have hg1m : g1 ⟨(1 : K) ⊗ₜ[R] m⟩ =
      (⟨(1 : K) ⊗ₜ[R] (fFun m : NR)⟩ : ExtCarrier R K A N.obj) := rfl
  rw [h1f, hg1m, ExtCarrier.tmul_smul_mk N.obj _ _ _ (fFun m : NR), mul_one, h1f]

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
lemma ksmul_mul_fg {M N : FGModuleCat.{u} (K ⊗[R] A)} (a₁ a₂ : K) (ψ : M ⟶ N) :
    a₁ • (a₂ • ψ) = (a₁ * a₂) • ψ := by
  apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  rw [ksmul_fgMod, ksmul_fgMod, ksmul_fgMod, ← mul_smul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
lemma ksmul_comp_fg {M N P : FGModuleCat.{u} (K ⊗[R] A)} (k : K) (f : M ⟶ N) (g : N ⟶ P) :
    (k • f) ≫ g = k • (f ≫ g) := by
  apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change g.hom.hom ((k • f).hom.hom x) = (k • (f ≫ g)).hom.hom x
  rw [ksmul_fgMod, ksmul_fgMod, map_smul]; rfl

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Module.Finite R A]
  [Module.Free R A] in
lemma comp_ksmul_fg {M N P : FGModuleCat.{u} (K ⊗[R] A)} (f : M ⟶ N) (k : K) (g : N ⟶ P) :
    f ≫ (k • g) = k • (f ≫ g) := by
  apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change (k • g).hom.hom (f.hom.hom x) = (k • (f ≫ g)).hom.hom x
  rw [ksmul_fgMod, ksmul_fgMod]; rfl

omit [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma clear_denom_chainMap {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a b : ℤ)
    [W₁.IsStrictlyGE a] [W₁.IsStrictlyLE b]
    (φ : ((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W₁ ⟶
         ((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W₂) :
    ∃ (s : R) (_ : s ≠ 0) (f : W₁ ⟶ W₂),
      ((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map f =
        (algebraMap R K s) • φ := by
  classical
  have : (scalarExtMod R K A).Faithful := scalarExtMod_faithful R K A
  choose sN hsN fN hfN using fun n : ℤ => clear_denom_hom R K A (φ.f n)
  let I : Finset ℤ := Finset.Icc a b
  let s : R := ∏ n ∈ I, sN n
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.2 (fun n _ => hsN n)
  let gN : ∀ n : ℤ, W₁.X n ⟶ W₂.X n := fun n =>
    if hn : n ∈ I then (Finset.dvd_prod_of_mem sN hn).choose • fN n else 0
  have ksmul_mul : ∀ {X Y : FGModuleCat.{u} (K ⊗[R] A)} (a₁ a₂ : K) (ψ : X ⟶ Y),
      a₁ • (a₂ • ψ) = (a₁ * a₂) • ψ := fun a₁ a₂ ψ => (mul_smul a₁ a₂ ψ).symm
  have hgN : ∀ n : ℤ, (scalarExtMod R K A).map (gN n) = (algebraMap R K s) • φ.f n := by
    intro n
    by_cases hn : n ∈ I
    · simp only [gN, dif_pos hn]
      have hq : s = sN n * (Finset.dvd_prod_of_mem sN hn).choose :=
        (Finset.dvd_prod_of_mem sN hn).choose_spec
      rw [scalarExtMod_map_smul, hfN n]
      exact (ksmul_mul_fg R K A _ _ (φ.f n)).trans (by rw [← map_mul, mul_comm, ← hq])
    · simp only [gN, dif_neg hn, CategoryTheory.Functor.map_zero]
      have hmem : ¬ (a ≤ n ∧ n ≤ b) := by simpa [I, Finset.mem_Icc] using hn
      have hz : IsZero (W₁.X n) := by
        rcases not_and_or.1 hmem with h | h
        · exact W₁.isZero_of_isStrictlyGE a n (by omega)
        · exact W₁.isZero_of_isStrictlyLE b n (by omega)
      exact ((scalarExtMod R K A).map_isZero hz).eq_of_src _ _
  refine ⟨s, hs, { f := gN, comm' := fun i j _ => (scalarExtMod R K A).map_injective (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hgN i, hgN j]
    change (algebraMap R K s • φ.f i) ≫
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W₂).d i j =
      (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W₁).d i j ≫
        (algebraMap R K s • φ.f j)
    rw [Linear.smul_comp, Linear.comp_smul]
    exact congrArg (algebraMap R K s • ·) (φ.comm i j)) }, ?_⟩
  exact HomologicalComplex.Hom.ext (funext hgN)

omit [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma clear_denom_homotopy {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a b : ℤ)
    [W₁.IsStrictlyGE a] [W₁.IsStrictlyLE b] {f : W₁ ⟶ W₂}
    (H : Homotopy (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0) :
    ∃ (s : R) (_ : s ≠ 0), Nonempty (Homotopy (s • f) 0) := by
  classical
  have : (scalarExtMod R K A).Faithful := scalarExtMod_faithful R K A
  choose sPQ hsPQ hPQ hhPQ using fun p q : ℤ => clear_denom_hom R K A (H.hom p q)
  let I : Finset ℤ := Finset.Icc a b
  let s : R := ∏ p ∈ I, sPQ p (p - 1)
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p _ => hsPQ p (p - 1))
  let kPQ : ∀ p q : ℤ, W₁.X p ⟶ W₂.X q := fun p q =>
    if hp : p ∈ I then
      if hq : p - 1 = q then
        ((Finset.dvd_prod_of_mem (fun i => sPQ i (i - 1)) hp).choose • hPQ p (p - 1)) ≫
          eqToHom (congrArg W₂.X hq)
      else 0
    else 0
  have hkPQ : ∀ p q : ℤ, (scalarExtMod R K A).map (kPQ p q) =
      (algebraMap R K s) • H.hom p q := by
    intro p q
    by_cases hp : p ∈ I
    · by_cases hq : p - 1 = q
      · subst hq
        simp only [kPQ, dif_pos hp, dif_pos rfl, eqToHom_refl, Category.comp_id]
        have hdvd := (Finset.dvd_prod_of_mem (fun i => sPQ i (i - 1)) hp).choose_spec
        rw [scalarExtMod_map_smul, hhPQ p (p - 1)]
        exact (ksmul_mul_fg R K A _ _ (H.hom p (p - 1))).trans
          (by rw [← map_mul, mul_comm, ← hdvd])
      · simp only [kPQ, dif_pos hp, dif_neg hq, CategoryTheory.Functor.map_zero]
        have hrel : ¬ (ComplexShape.up ℤ).Rel q p := by change ¬ (q + 1 = p); omega
        rw [H.zero p q hrel, smul_zero]; rfl
    · simp only [kPQ, dif_neg hp, CategoryTheory.Functor.map_zero]
      have hmem : ¬ (a ≤ p ∧ p ≤ b) := by simpa [I, Finset.mem_Icc] using hp
      have hz : IsZero (W₁.X p) := by
        rcases not_and_or.1 hmem with h | h
        · exact W₁.isZero_of_isStrictlyGE a p (by omega)
        · exact W₁.isZero_of_isStrictlyLE b p (by omega)
      exact ((scalarExtMod R K A).map_isZero hz).eq_of_src _ _
  refine ⟨s, hs, ⟨{
    hom := kPQ
    zero := fun p q hpq => by
      have hq : p - 1 ≠ q := by change ¬ (q + 1 = p) at hpq; omega
      by_cases hp : p ∈ I <;> simp [kPQ, hp, hq]
    comm := fun p => (scalarExtMod R K A).map_injective (by
      have hcomm := congrArg (algebraMap R K s • ·) (H.comm p)
      simp only [HomologicalComplex.zero_f_apply, add_zero] at hcomm ⊢
      have hrk : (scalarExtMod R K A).map ((s • f).f p) =
          algebraMap R K s • (scalarExtMod R K A).map (f.f p) :=
        scalarExtMod_map_smul R K A s (f.f p)
      rw [hrk]
      change algebraMap R K s •
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map f).f p = _
      rw [hcomm, smul_add, Functor.map_add]
      congr 1
      · rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
          dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
          CategoryTheory.Functor.map_comp, hkPQ, ← comp_ksmul_fg R K A]; rfl
      · rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1),
          CategoryTheory.Functor.map_comp, hkPQ, ← ksmul_comp_fg R K A]; rfl) }⟩⟩

/-! ### Section 3: Lattice model of any strictly bounded complex in `FGModuleCat (K ⊗[R] A)` -/

omit [Module.Free R A] in
lemma exists_lattice_model (V : CochainComplex (FGModuleCat.{u} (K ⊗[R] A)) ℤ) (a b : ℤ)
    [V.IsStrictlyGE a] [V.IsStrictlyLE b] :
    ∃ (W : CochainComplex (LatticeCat R A) ℤ) (_ : W.IsStrictlyGE a) (_ : W.IsStrictlyLE b),
      Nonempty (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W ≅ V) := by
  classical
  let toKA : A →+* K ⊗[R] A := Algebra.TensorProduct.includeRight.toRingHom
  let vAsA : ∀ n : ℤ, ModuleCat.{u} A := fun n =>
    (ModuleCat.restrictScalars toKA).obj (V.X n).obj
  choose SV hSV using fun n : ℤ => (V.X n).property.fg_top
  let asA : ∀ n : ℤ, Finset (V.X n).obj → Finset (vAsA n) := fun _ S =>
    S.map ⟨id, fun _ _ h => h⟩
  let dA : ∀ n m : ℤ, vAsA n ⟶ vAsA m := fun n m =>
    (ModuleCat.restrictScalars toKA).map (V.d n m).hom
  let subA : ∀ k : ℕ, { L : Submodule A (vAsA (a + k)) //
      L.FG ∧ ∀ g ∈ SV (a + k), (g : vAsA (a + k)) ∈ L } :=
    Nat.rec
      ⟨Submodule.span A (asA (a + (0 : ℕ)) (SV (a + (0 : ℕ))) : Set (vAsA (a + (0 : ℕ)))),
       ⟨asA (a + (0 : ℕ)) (SV (a + (0 : ℕ))), rfl⟩,
       fun _ hg => Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_map.2 ⟨_, hg, rfl⟩))⟩
      (fun k prev =>
        let G : Finset (vAsA (a + k)) := prev.2.1.choose
        let T : Finset (vAsA (a + ↑(k + 1))) :=
          asA (a + ↑(k + 1)) (SV (a + ↑(k + 1))) ∪
            G.image (fun x : vAsA (a + k) => dA (a + ↑k) (a + ↑(k + 1)) x)
        ⟨Submodule.span A (T : Set (vAsA (a + ↑(k + 1)))), ⟨T, rfl⟩,
         fun _ hg => Submodule.subset_span (Finset.mem_coe.2
           (Finset.mem_union_left _ (Finset.mem_map.2 ⟨_, hg, rfl⟩)))⟩)
  let castSub : ∀ {m n : ℤ}, m = n → Submodule A (vAsA m) → Submodule A (vAsA n) :=
    fun h L => h ▸ L
  let Lsub : ∀ n : ℤ, Submodule A (vAsA n) := fun n =>
    if h : a ≤ n ∧ n ≤ b then
      castSub (by omega : a + ↑(n - a).toNat = n) (subA (n - a).toNat).1
    else ⊥
  have hLsub_eq : ∀ (k : ℕ), a + (k : ℤ) ≤ b → Lsub (a + k) = (subA k).1 := by
    intro k hkb
    have cond : a ≤ a + (k : ℤ) ∧ a + (k : ℤ) ≤ b := ⟨by omega, hkb⟩
    have hkeq : (a + (k : ℤ) - a).toNat = k := by omega
    have haux : ∀ (k' : ℕ) (h' : a + (k' : ℤ) = a + (k : ℤ)),
        k' = k → castSub h' (subA k').1 = (subA k).1 := by
      rintro k' h' rfl; cases h'; rfl
    simp only [Lsub, dif_pos cond]
    exact haux _ _ hkeq
  have hLfg : ∀ n : ℤ, (Lsub n).FG := by
    intro n
    by_cases h : a ≤ n ∧ n ≤ b
    · let k : ℕ := (n - a).toNat
      have hk : a + (k : ℤ) = n := by omega
      have haux : ∀ m : ℤ, a + (k : ℤ) = m → m ≤ b → (Lsub m).FG := by
        rintro _ rfl hmb; rw [hLsub_eq k hmb]; exact (subA k).2.1
      exact haux n hk h.2
    · simp only [Lsub, dif_neg h]; exact Submodule.fg_bot
  let vK : ∀ {n : ℤ}, vAsA n → (V.X n).obj := fun x => x
  have hto_alg : ∀ r : R, toKA (algebraMap R A r) = algebraMap K (K ⊗[R] A) (algebraMap R K r) := by
    intro r
    change ((1 : K) ⊗ₜ[R] algebraMap R A r : K ⊗[R] A) = algebraMap K (K ⊗[R] A) (algebraMap R K r)
    have h1 : algebraMap R A r = r • (1 : A) := Algebra.algebraMap_eq_smul_one r
    have h2 : algebraMap K (K ⊗[R] A) (algebraMap R K r) = algebraMap R K r ⊗ₜ[R] (1 : A) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, h2, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  have hLlat : ∀ n : ℤ, isLattice R A (ModuleCat.of A (Lsub n)) := by
    intro n
    have hfgA : Module.Finite A (ModuleCat.of A (Lsub n)) := Module.Finite.iff_fg.2 (hLfg n)
    let MR := (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A (Lsub n))
    have : Module.Finite R MR := by
      have : Module.Finite A MR := hfgA
      have : IsScalarTower R A MR := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
      exact Module.Finite.trans A MR
    have : Module.IsTorsionFree R MR := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro r x hrx
      by_cases hr : r = 0
      · exact Or.inl hr
      · right
        apply Subtype.ext
        have hval : toKA (algebraMap R A r) • vK x.1 = 0 := congrArg Subtype.val hrx
        rw [hto_alg r, IsScalarTower.algebraMap_smul] at hval
        have hrK : algebraMap R K r ≠ 0 :=
          fun h0 => hr ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h0)
        exact (smul_eq_zero.1 hval).resolve_left hrK
    exact ⟨hfgA, Module.free_of_finite_type_torsion_free'⟩
  have hLd : ∀ n : ℤ, ∀ x ∈ Lsub n, dA n (n + 1) x ∈ Lsub (n + 1) := by
    intro n x hx
    by_cases h1 : a ≤ n ∧ n ≤ b
    · by_cases h2 : n + 1 ≤ b
      · let k : ℕ := (n - a).toNat
        have hk : a + (k : ℤ) = n := by omega
        have haux : ∀ (m : ℤ), a + (k : ℤ) = m → a + (k : ℤ) + 1 ≤ b →
            ∀ y ∈ Lsub m, dA m (m + 1) y ∈ Lsub (m + 1) := by
          intro m hm hmb y hy
          subst hm
          rw [hLsub_eq k (by omega), ← (subA k).2.1.choose_spec] at hy
          have h1eq : a + (k : ℤ) + 1 = a + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          suffices ∀ (m' : ℤ), m' = a + ((k + 1 : ℕ) : ℤ) →
              dA (a + ↑k) m' y ∈ Lsub m' from this _ h1eq
          rintro _ rfl
          rw [hLsub_eq (k + 1) (by push_cast; omega)]
          refine Submodule.span_induction (fun g hg => ?_) ?_ (fun u v _ _ hu hv => ?_)
            (fun c u _ hu => ?_) hy
          · exact Submodule.subset_span (Finset.mem_coe.2
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
          · rw [(dA _ _).hom.map_zero]; exact Submodule.zero_mem _
          · rw [(dA _ _).hom.map_add]; exact Submodule.add_mem _ hu hv
          · rw [(dA _ _).hom.map_smul]; exact Submodule.smul_mem _ c hu
        exact haux n hk (by omega) x hx
      · have hz : IsZero (V.X (n + 1)) := V.isZero_of_isStrictlyLE b (n + 1) (by omega)
        have hzero : V.d n (n + 1) = 0 := hz.eq_of_tgt _ _
        have hd0 : dA n (n + 1) x = 0 := by simp [dA, hzero]
        rw [hd0]; exact Submodule.zero_mem _
    · simp only [Lsub, dif_neg h1, Submodule.mem_bot] at hx
      rw [hx, (dA _ _).hom.map_zero]; exact Submodule.zero_mem _
  let Wobj : ℤ → LatticeCat R A := fun n => ⟨ModuleCat.of A (Lsub n), hLlat n⟩
  let Wd : ∀ n : ℤ, Wobj n ⟶ Wobj (n + 1) := fun n =>
    ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := fun x => ⟨dA n (n + 1) x.1, hLd n x.1 x.2⟩
        map_add' := fun x y => Subtype.ext ((dA n (n + 1)).hom.map_add x.1 y.1)
        map_smul' := fun c x => Subtype.ext ((dA n (n + 1)).hom.map_smul c x.1) })
  let W : CochainComplex (LatticeCat R A) ℤ := CochainComplex.of Wobj Wd (fun n => by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply Subtype.ext
    have hdc : V.d n (n + 1) ≫ V.d (n + 1) (n + 1 + 1) = 0 := V.d_comp_d _ _ _
    exact LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.1 ((ModuleCat.isFG (K ⊗[R] A)).ι.congr_map hdc)) (vK x.1))
  have hWzero : ∀ n : ℤ, ¬ (a ≤ n ∧ n ≤ b) → IsZero (W.X n) := by
    intro n hn
    have hsub : Subsingleton (Lsub n) := by simp only [Lsub, dif_neg hn]; infer_instance
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact Subsingleton.elim _ _
  have hWge : W.IsStrictlyGE a :=
    (CochainComplex.isStrictlyGE_iff W a).2 (fun n hn => hWzero n (by omega))
  have hWle : W.IsStrictlyLE b :=
    (CochainComplex.isStrictlyLE_iff W b).2 (fun n hn => hWzero n (by omega))
  let φBil : ∀ n : ℤ,
      K →ₗ[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj (W.X n).obj) →ₗ[R] (V.X n).obj :=
    fun n =>
      { toFun := fun k =>
          { toFun := fun x => k • vK x.1
            map_add' := fun x y => smul_add k (vK x.1) (vK y.1)
            map_smul' := fun r x => by
              dsimp
              change k • (toKA (algebraMap R A r) • vK x.1) =
                algebraMap R K r • (k • vK x.1)
              rw [hto_alg r, IsScalarTower.algebraMap_smul, smul_comm] }
        map_add' := fun k₁ k₂ => LinearMap.ext (fun x => add_smul k₁ k₂ (vK x.1))
        map_smul' := fun r k => LinearMap.ext (fun x => by
          change (r • k) • vK x.1 = algebraMap R K r • (k • vK x.1)
          rw [Algebra.smul_def, mul_smul]) }
  let φDeg : ∀ n : ℤ, (scalarExtMod R K A).obj (W.X n) ⟶ V.X n := fun n =>
    ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := fun z => TensorProduct.lift (φBil n) z.val
        map_add' := fun x y => map_add (TensorProduct.lift (φBil n)) x.val y.val
        map_smul' := fun u z => by
          rcases z with ⟨zv⟩
          dsimp
          refine TensorProduct.induction_on u ?_ (fun k₁ c => ?_) (fun p q hp hq => ?_)
          · change TensorProduct.lift (φBil n) ((0 : ExtCarrier R K A (W.X n).obj).val) = _
            simp
          · refine TensorProduct.induction_on zv ?_ (fun k₂ x => ?_) (fun p q hp hq => ?_)
            · change TensorProduct.lift (φBil n)
                (((k₁ ⊗ₜ[R] c : K ⊗[R] A) • (0 : ExtCarrier R K A (W.X n).obj)).val) = _
              simp
            · change TensorProduct.lift (φBil n)
                (((k₁ ⊗ₜ[R] c : K ⊗[R] A) • (⟨k₂ ⊗ₜ[R] x⟩ : ExtCarrier R K A (W.X n).obj)).val) =
                (k₁ ⊗ₜ[R] c : K ⊗[R] A) • (k₂ • vK x.1)
              rw [ExtCarrier.tmul_smul_mk]
              let xv : (V.X n).obj := vK (x : Lsub n).1
              change (k₁ * k₂) • (toKA c • xv) = (k₁ ⊗ₜ[R] c : K ⊗[R] A) • (k₂ • xv)
              have hfac : (k₁ ⊗ₜ[R] c : K ⊗[R] A) =
                  algebraMap K (K ⊗[R] A) k₁ * toKA c := by
                rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
                  TensorProduct.smul_tmul', smul_eq_mul, mul_one]
                change k₁ ⊗ₜ[R] c = (k₁ ⊗ₜ[R] (1 : A)) * ((1 : K) ⊗ₜ[R] c)
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
              have hk₂ : k₂ • xv = algebraMap K (K ⊗[R] A) k₂ • xv :=
                (IsScalarTower.algebraMap_smul (K ⊗[R] A) k₂ xv).symm
              have h1 : (k₁ ⊗ₜ[R] c : K ⊗[R] A) • (k₂ • xv) =
                  algebraMap K (K ⊗[R] A) k₁ • (toKA c • (k₂ • xv)) := by
                rw [hfac, mul_smul]
              have h2 : toKA c • (k₂ • xv) = k₂ • (toKA c • xv) := by
                rw [hk₂, ← mul_smul, ← Algebra.commutes k₂ (toKA c), mul_smul,
                  IsScalarTower.algebraMap_smul]
              rw [h1, h2, IsScalarTower.algebraMap_smul, mul_smul]
            · have hadd_smul : (k₁ ⊗ₜ[R] c : K ⊗[R] A) •
                  ((⟨p⟩ : ExtCarrier R K A (W.X n).obj) + ⟨q⟩) =
                  (k₁ ⊗ₜ[R] c : K ⊗[R] A) • ⟨p⟩ + (k₁ ⊗ₜ[R] c : K ⊗[R] A) • ⟨q⟩ :=
                smul_add _ _ _
              have hval : ((k₁ ⊗ₜ[R] c : K ⊗[R] A) • (⟨p + q⟩ : ExtCarrier R K A (W.X n).obj)).val =
                  ((k₁ ⊗ₜ[R] c : K ⊗[R] A) • (⟨p⟩ : ExtCarrier R K A (W.X n).obj)).val +
                  ((k₁ ⊗ₜ[R] c : K ⊗[R] A) • (⟨q⟩ : ExtCarrier R K A (W.X n).obj)).val :=
                congrArg ExtCarrier.val hadd_smul
              change TensorProduct.lift (φBil n)
                  (((k₁ ⊗ₜ[R] c : K ⊗[R] A) • (⟨p + q⟩ : ExtCarrier R K A (W.X n).obj)).val) =
                (k₁ ⊗ₜ[R] c : K ⊗[R] A) •
                  TensorProduct.lift (φBil n) (p + q)
              rw [hval, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hp hq
          · change TensorProduct.lift (φBil n)
              (((p + q : K ⊗[R] A) • (⟨zv⟩ : ExtCarrier R K A _)).val) = _
            rw [add_smul, ExtCarrier.add_val, map_add, add_smul, hp, hq] })
  have hφIso : ∀ n : ℤ, IsIso (φDeg n) := by
    intro n
    have hbij : Function.Bijective (φDeg n).hom.hom := by
      constructor
      · intro z₁ z₂ hz
        change ExtCarrier R K A (W.X n).obj at z₁ z₂
        rcases z₁ with ⟨z₁⟩; rcases z₂ with ⟨z₂⟩
        apply congrArg ExtCarrier.mk
        have h0 : TensorProduct.lift (φBil n) (z₁ - z₂) = 0 := by
          rw [map_sub, sub_eq_zero]; exact hz
        obtain ⟨s, hs, x, hx⟩ := exists_common_denom R K A (z₁ - z₂)
        rw [hx] at h0
        have hsK : (algebraMap R K s)⁻¹ ≠ 0 := inv_ne_zero
          (fun h => hs ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h))
        change (algebraMap R K s)⁻¹ • vK x.1 = 0 at h0
        have hx0 : x = 0 := Subtype.ext ((smul_eq_zero.1 h0).resolve_left hsK)
        exact sub_eq_zero.1 (by rw [hx, hx0, TensorProduct.tmul_zero])
      · intro v
        by_cases hn : a ≤ n ∧ n ≤ b
        · have hv : v ∈ Submodule.span (K ⊗[R] A) (SV n : Set (V.X n).obj) :=
            hSV n ▸ Submodule.mem_top
          have hSVsub : ∀ g ∈ SV n, (g : vAsA n) ∈ Lsub n := by
            let k : ℕ := (n - a).toNat
            have hk : a + (k : ℤ) = n := by omega
            have haux : ∀ m : ℤ, a + (k : ℤ) = m → m ≤ b → ∀ g ∈ SV m, (g : vAsA m) ∈ Lsub m := by
              rintro _ rfl hmb g hg
              rw [hLsub_eq k hmb]; exact (subA k).2.2 g hg
            exact haux n hk hn.2
          change v ∈ LinearMap.range (φDeg n).hom.hom
          refine Submodule.span_le.2 (fun g hg => ?_) hv
          let gW : (ModuleCat.restrictScalars (algebraMap R A)).obj (W.X n).obj :=
            (⟨g, hSVsub g (Finset.mem_coe.1 hg)⟩ : Lsub n)
          exact ⟨(⟨(1 : K) ⊗ₜ[R] gW⟩ : ExtCarrier R K A (W.X n).obj), one_smul K g⟩
        · have hz : IsZero (V.X n) := by
            rcases not_and_or.1 hn with h | h
            · exact V.isZero_of_isStrictlyGE a n (by omega)
            · exact V.isZero_of_isStrictlyLE b n (by omega)
          refine ⟨0, ?_⟩
          have hid : 𝟙 (V.X n) = 0 := hz.eq_of_src _ _
          have hv0 : v = 0 := by
            have h1 : ((ModuleCat.isFG (K ⊗[R] A)).ι.map (𝟙 (V.X n))).hom v = 0 := by
              rw [hid]; rfl
            exact h1
          rw [hv0]; exact map_zero _
    let eLin := LinearEquiv.ofBijective (φDeg n).hom.hom hbij
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom eLin.symm.toLinearMap),
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext eLin.symm_apply_apply)),
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext eLin.apply_symm_apply))⟩
  let φ : ((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W ⟶ V :=
    { f := φDeg
      comm' := fun i j hij => by
        cases (show i + 1 = j from hij)
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z0
        change ExtCarrier R K A (W.X i).obj at z0; rcases z0 with ⟨z⟩
        let c1 : ExtCarrier R K A (W.X i).obj →ₗ[K ⊗[R] A] (V.X (i + 1)).obj :=
          (φDeg i ≫ V.d i (i + 1)).hom.hom
        let c2 : ExtCarrier R K A (W.X i).obj →ₗ[K ⊗[R] A] (V.X (i + 1)).obj :=
          ((scalarExtMod R K A).map (W.d i (i + 1)) ≫ φDeg (i + 1)).hom.hom
        change c1 ⟨z⟩ = c2 ⟨z⟩
        refine TensorProduct.induction_on z
          (by change c1 0 = c2 0; simp)
          (fun k x => ?_)
          (fun u v hu hv => by
            change c1 (⟨u⟩ + ⟨v⟩) = c2 (⟨u⟩ + ⟨v⟩)
            rw [map_add, map_add]; exact congrArg₂ (· + ·) hu hv)
        change (V.d i (i + 1)).hom.hom (k • vK x.1) = k • vK ((W.d i (i + 1)).hom x).1
        have hWd : W.d i (i + 1) = Wd i := CochainComplex.of_d Wobj Wd i
        rw [hWd, ← IsScalarTower.algebraMap_smul (K ⊗[R] A) k (vK x.1),
          (V.d i (i + 1)).hom.hom.map_smul, IsScalarTower.algebraMap_smul]
        rfl }
  have : ∀ n : ℤ, IsIso (φ.f n) := hφIso
  have : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  exact ⟨W, hWge, hWle, ⟨asIso φ⟩⟩

/-! ### Section 4: Acyclicity after `K ⊗[R] (-)` implies `R`-torsion in `D^b(L_A)` -/

noncomputable def mkBounded {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    (W : CochainComplex (LatticeCat R A) ℤ) (a b : ℤ) [W.IsStrictlyGE a] [W.IsStrictlyLE b] :
    BoundedLatticeHomotopy R A :=
  ⟨(HomotopyCategory.quotient _ _).obj W,
   ⟨(HomotopyCategory.plus_quotient_obj_iff W).2 ⟨a, inferInstance⟩,
    ⟨W, b, inferInstance, ⟨Iso.refl _⟩⟩⟩⟩

noncomputable def mkBoundedMap {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a₁ b₁ a₂ b₂ : ℤ)
    [W₁.IsStrictlyGE a₁] [W₁.IsStrictlyLE b₁] [W₂.IsStrictlyGE a₂] [W₂.IsStrictlyLE b₂]
    (f : W₁ ⟶ W₂) : mkBounded W₁ a₁ b₁ ⟶ mkBounded W₂ a₂ b₂ :=
  ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map f)

lemma isStrictlyLE_mappingCone {V : Type*} [Category* V] [Preadditive V] [HasZeroObject V]
    [HasBinaryBiproducts V] {X Y : CochainComplex V ℤ} (f : X ⟶ Y) (b₁ b₂ b : ℤ)
    [X.IsStrictlyLE b₁] [Y.IsStrictlyLE b₂] (hb₁ : b₁ - 1 ≤ b) (hb₂ : b₂ ≤ b) :
    (CochainComplex.mappingCone f).IsStrictlyLE b :=
  (CochainComplex.isStrictlyLE_iff _ b).2 (fun i hi =>
    (CochainComplex.mappingCone.isZero_X_iff f i).2
      ⟨X.isZero_of_isStrictlyLE b₁ (i + 1) (by omega),
       Y.isZero_of_isStrictlyLE b₂ i (by omega)⟩)

instance shift_linear_boundedLatticeDerived {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    (n : ℤ) : (shiftFunctor (BoundedLatticeDerived R A) n).Linear R := by
  have : ∀ m : ℤ, (shiftFunctor (BoundedLatticeHomotopy R A) m).Linear R := fun m =>
    { map_smul := fun {X Y} f r => (homotopyBounded (LatticeCat R A)).ι.map_injective (by
        let ι := (homotopyBounded (LatticeCat R A)).ι
        rw [← cancel_mono ((ι.commShiftIso m).hom.app Y)]
        calc ι.map ((r • f)⟦m⟧') ≫ (ι.commShiftIso m).hom.app Y
            = (ι.commShiftIso m).hom.app X ≫ (ι.map (r • f))⟦m⟧' :=
              ι.commShiftIso_hom_naturality (r • f) m
          _ = (ι.commShiftIso m).hom.app X ≫ (r • (ι.map f)⟦m⟧') := by
              rw [Functor.Linear.map_smul, Functor.Linear.map_smul]
          _ = r • ((ι.commShiftIso m).hom.app X ≫ (ι.map f)⟦m⟧') := by rw [Linear.comp_smul]
          _ = r • (ι.map (f⟦m⟧') ≫ (ι.commShiftIso m).hom.app Y) := by
              rw [← ι.commShiftIso_hom_naturality f m]
          _ = ι.map (r • (f⟦m⟧')) ≫ (ι.commShiftIso m).hom.app Y := by
              rw [Functor.Linear.map_smul, Linear.smul_comp]) }
  exact additive_shift_linear R (isAcyclicLattice R A).trW.Q (isAcyclicLattice R A).trW n

instance shift_additive_torsQuot {R : Type*} [CommRing R] [IsDomain R]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear R D]
    [∀ m : ℤ, (shiftFunctor D m).Additive] [∀ m : ℤ, (shiftFunctor D m).Linear R]
    [Pretriangulated D] [IsTriangulated D] (n : ℤ) :
    (shiftFunctor (TorsQuot R D) n).Additive := by
  let W := (isRTorsion R D).trW
  let Q := W.Q
  have : (Q ⋙ shiftFunctor (TorsQuot R D) n).Additive :=
    Functor.additive_of_iso (Q.commShiftIso n)
  exact (Localization.functor_additive_iff Q W (shiftFunctor (TorsQuot R D) n)).2 inferInstance

instance shift_additive_fullSubcategory {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
    [∀ m : ℤ, (shiftFunctor D m).Additive] (P : ObjectProperty D) [P.IsStableUnderShift ℤ]
    (n : ℤ) : (shiftFunctor P.FullSubcategory n).Additive where
  map_add {X Y} f g := P.ι.map_injective (by
    rw [← cancel_mono ((P.ι.commShiftIso n).hom.app Y),
      P.ι.commShiftIso_hom_naturality (f + g) n, Functor.map_add, Functor.map_add,
      Preadditive.comp_add, ← P.ι.commShiftIso_hom_naturality f n,
      ← P.ι.commShiftIso_hom_naturality g n, ← Preadditive.add_comp, Functor.map_add])

lemma zero_to_mem_trW {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ m : ℤ, (shiftFunctor D m).Additive] [Pretriangulated D]
    (P : ObjectProperty D) [P.IsTriangulated] {X : D} (hX : P X) :
    P.trW (0 : (0 : D) ⟶ X) := by
  refine ⟨X, 𝟙 X, 0, ?_, hX⟩
  refine isomorphic_distinguished _ (inv_rot_of_distTriang _ (contractible_distinguished X)) _
    (Triangle.isoMk _ _ (Functor.mapZeroObject (shiftFunctor D (-1 : ℤ))).symm
      (Iso.refl X) (Iso.refl X) ?_ ?_ ?_)
  · exact IsZero.eq_of_src (isZero_zero D) _ _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact IsZero.eq_of_tgt (Functor.map_isZero (shiftFunctor D (1 : ℤ))
      (Functor.map_isZero (shiftFunctor D (-1 : ℤ)) (isZero_zero D))) _ _

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
/-- Exactness criterion for the mapping cone of a chain map of lattices in `ModuleCat A`. -/
lemma mappingCone_acyclic_of_elem {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (f : W₁ ⟶ W₂)
    (hcone : ∀ (n : ℤ) (w : (W₁.X (n + 1)).obj) (y : (W₂.X n).obj),
      (W₁.d (n + 1) (n + 2)).hom w = 0 →
      (f.f (n + 1)).hom w + (W₂.d n (n + 1)).hom y = 0 →
      ∃ (w₀ : (W₁.X n).obj) (y₀ : (W₂.X (n - 1)).obj),
        -(W₁.d n (n + 1)).hom w₀ = w ∧
        (f.f n).hom w₀ + (W₂.d (n - 1) n).hom y₀ = y) :
    ∀ n : ℤ, (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone f)).ExactAt n := by
  let _ : (isLattice R A).ι.Additive := {}
  let C := CochainComplex.mappingCone f
  let fstV : ∀ (p q : ℤ), p + 1 = q → (C.X p ⟶ W₁.X q) :=
    fun p q hpq => (CochainComplex.mappingCone.fst f).1.v p q hpq
  let sndV : ∀ m : ℤ, C.X m ⟶ W₂.X m :=
    fun m => (CochainComplex.mappingCone.snd f).v m m (add_zero m)
  let inlV : ∀ (p q : ℤ), p + 1 = q → (W₁.X q ⟶ C.X p) :=
    fun p q hpq => (CochainComplex.mappingCone.inl f).v q p (by omega)
  let inrV : ∀ m : ℤ, W₂.X m ⟶ C.X m :=
    fun m => (CochainComplex.mappingCone.inr f).f m
  have appEq : ∀ {X Y : LatticeCat R A} {u v : X ⟶ Y}, u = v → ∀ x : X.obj, u.hom x = v.hom x :=
    fun h x => by rw [h]
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z hz
  have hdz : (C.d n (n + 1)).hom z = 0 := hz
  let w : (W₁.X (n + 1)).obj := (fstV n (n + 1) rfl).hom z
  let y : (W₂.X n).obj := (sndV n).hom z
  have hdw : (W₁.d (n + 1) (n + 2)).hom w = 0 := by
    have hv := appEq (CochainComplex.mappingCone.d_fst_v f n (n + 1) (n + 2) rfl (by omega)) z
    change (fstV (n + 1) (n + 2) (by omega)).hom ((C.d n (n + 1)).hom z) =
      -((W₁.d (n + 1) (n + 2)).hom w) at hv
    rw [hdz, map_zero] at hv
    exact neg_eq_zero.1 hv.symm
  have hfy : (f.f (n + 1)).hom w + (W₂.d n (n + 1)).hom y = 0 := by
    have hv := appEq (CochainComplex.mappingCone.d_snd_v f n (n + 1) rfl) z
    change (sndV (n + 1)).hom ((C.d n (n + 1)).hom z) =
      (f.f (n + 1)).hom w + (W₂.d n (n + 1)).hom y at hv
    rw [hdz, map_zero] at hv
    exact hv.symm
  obtain ⟨w₀, y₀, hw₀, hy₀⟩ := hcone n w y hdw hfy
  let z₀ : (C.X (n - 1)).obj :=
    (inlV (n - 1) n (by omega)).hom w₀ + (inrV (n - 1)).hom y₀
  have hfst : (fstV (n - 1) n (by omega)).hom z₀ = w₀ := by
    have h1 := appEq (CochainComplex.mappingCone.inl_v_fst_v f n (n - 1) (by omega)) w₀
    have hnm1 : (n - 1) + 1 = n := by omega
    have h2 := appEq (by simp [inrV, fstV] : inrV (n - 1) ≫ fstV (n - 1) n hnm1 = 0) y₀
    change (fstV (n - 1) n (by omega)).hom.hom
      ((inlV (n - 1) n (by omega)).hom w₀ + (inrV (n - 1)).hom y₀) = w₀
    rw [map_add]; exact (congrArg₂ (· + ·) h1 h2).trans (add_zero w₀)
  have hsnd : (sndV (n - 1)).hom z₀ = y₀ := by
    have hnm1' : (n - 1) + 1 = n := by omega
    have h1 := appEq (by simp [inlV, sndV] : inlV (n - 1) n hnm1' ≫ sndV (n - 1) = 0) w₀
    have h2 := appEq (CochainComplex.mappingCone.inr_f_snd_v f (n - 1)) y₀
    change (sndV (n - 1)).hom.hom
      ((inlV (n - 1) n (by omega)).hom w₀ + (inrV (n - 1)).hom y₀) = y₀
    rw [map_add]; exact (congrArg₂ (· + ·) h1 h2).trans (zero_add y₀)
  refine ⟨z₀, ?_⟩
  change (C.d (n - 1) n).hom z₀ = z
  have hdecomp : ∀ t : (C.X n).obj,
      (inlV n (n + 1) rfl).hom ((fstV n (n + 1) rfl).hom t) + (inrV n).hom ((sndV n).hom t) = t :=
    fun t => appEq (CochainComplex.mappingCone.id_X f n (n + 1) rfl) t
  rw [← hdecomp ((C.d (n - 1) n).hom z₀), ← hdecomp z]
  congr 1
  · congr 1
    have hv := appEq (CochainComplex.mappingCone.d_fst_v f (n - 1) n (n + 1) (by omega) rfl) z₀
    change (fstV n (n + 1) rfl).hom ((C.d (n - 1) n).hom z₀) =
      -((W₁.d n (n + 1)).hom ((fstV (n - 1) n (by omega)).hom z₀)) at hv
    rw [hv, hfst, hw₀]
  · congr 1
    have hv := appEq (CochainComplex.mappingCone.d_snd_v f (n - 1) n (by omega)) z₀
    change (sndV n).hom ((C.d (n - 1) n).hom z₀) =
      (f.f n).hom ((fstV (n - 1) n (by omega)).hom z₀) +
        (W₂.d (n - 1) n).hom ((sndV (n - 1)).hom z₀) at hv
    rw [hv, hfst, hsnd, hy₀]

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma mkBounded_mem_acyclic_of_exact {W : CochainComplex (LatticeCat R A) ℤ} (a b : ℤ)
    [W.IsStrictlyGE a] [W.IsStrictlyLE b]
    (hex : ∀ n : ℤ, (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj W).ExactAt n) :
    isAcyclicLattice R A (mkBounded W a b) := by
  let _ : (isLattice R A).ι.Additive := {}
  change HomotopyCategory.subcategoryAcyclic (ModuleCat.{u} A)
    (((isLattice R A).ι.mapHomotopyCategory (ComplexShape.up ℤ)).obj
      ((HomotopyCategory.quotient _ _).obj W))
  exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt
    (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj W)).2 hex

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
/-- Canonical distinguished mapping-cone triangle in `BoundedLatticeHomotopy R A`. -/
lemma mappingCone_bounded_distTriang_of_mem {X Y : CochainComplex (LatticeCat R A) ℤ} (f : X ⟶ Y)
    (X₀ Y₀ Z₀ : BoundedLatticeHomotopy R A)
    (hX : X₀.obj = (HomotopyCategory.quotient _ _).obj X)
    (hY : Y₀.obj = (HomotopyCategory.quotient _ _).obj Y)
    (hZ : Z₀.obj = (HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone f)) :
    let fm : X₀ ⟶ Y₀ := ObjectProperty.homMk
      (eqToHom hX ≫ (HomotopyCategory.quotient _ _).map f ≫ eqToHom hY.symm)
    ∃ (g : Y₀ ⟶ Z₀) (h : Z₀ ⟶ X₀⟦(1 : ℤ)⟧), Triangle.mk fm g h ∈ distTriang _ := by
  intro fm
  let ι := (homotopyBounded (LatticeCat R A)).ι
  let g : Y₀ ⟶ Z₀ := ObjectProperty.homMk
    (eqToHom hY ≫ (HomotopyCategory.quotient _ _).map (CochainComplex.mappingCone.inr f) ≫
      eqToHom hZ.symm)
  let h : Z₀ ⟶ X₀⟦(1 : ℤ)⟧ := ObjectProperty.homMk
    (eqToHom hZ ≫ (CochainComplex.mappingCone.triangleh f).mor₃ ≫
      (eqToHom hX.symm)⟦(1 : ℤ)⟧' ≫ (ι.commShiftIso (1 : ℤ)).inv.app X₀)
  refine ⟨g, h, ?_⟩
  change ι.mapTriangle.obj (Triangle.mk fm g h) ∈ distTriang _
  refine isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished f) _ ?_
  refine Triangle.isoMk _ _ (eqToIso hX) (eqToIso hY) (eqToIso hZ) ?_ ?_ ?_
  · change fm.hom ≫ eqToHom hY = eqToHom hX ≫ (HomotopyCategory.quotient _ _).map f
    simp [fm]
  · change g.hom ≫ eqToHom hZ =
      eqToHom hY ≫ (HomotopyCategory.quotient _ _).map (CochainComplex.mappingCone.inr f)
    simp [g]
  · change (h.hom ≫ (ι.commShiftIso (1 : ℤ)).hom.app X₀) ≫ (eqToHom hX)⟦(1 : ℤ)⟧' =
      eqToHom hZ ≫ (CochainComplex.mappingCone.triangleh f).mor₃
    let m3 : (HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone f) ⟶
        ((HomotopyCategory.quotient _ _).obj X)⟦(1 : ℤ)⟧ :=
      (CochainComplex.mappingCone.triangleh f).mor₃
    have hh : h.hom = eqToHom hZ ≫ m3 ≫
        (eqToHom hX.symm)⟦(1 : ℤ)⟧' ≫ (ι.commShiftIso (1 : ℤ)).inv.app X₀ := rfl
    change (h.hom ≫ (ι.commShiftIso (1 : ℤ)).hom.app X₀) ≫ (eqToHom hX)⟦(1 : ℤ)⟧' =
      eqToHom hZ ≫ m3
    rw [hh]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    have hsh : (eqToHom hX.symm)⟦(1 : ℤ)⟧' ≫ (eqToHom hX)⟦(1 : ℤ)⟧' = 𝟙 _ := by
      rw [← (shiftFunctor _ (1 : ℤ)).map_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id]
    rw [hsh, Category.comp_id]

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma mappingCone_bounded_distTriang {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ}
    (a₁ b₁ a₂ b₂ : ℤ) [W₁.IsStrictlyGE a₁] [W₁.IsStrictlyLE b₁]
    [W₂.IsStrictlyGE a₂] [W₂.IsStrictlyLE b₂] (f : W₁ ⟶ W₂) :
    ∃ (Z : BoundedLatticeHomotopy R A)
      (_ : Z.obj = (HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone f))
      (g : mkBounded W₂ a₂ b₂ ⟶ Z) (h : Z ⟶ (mkBounded W₁ a₁ b₁)⟦(1 : ℤ)⟧),
      Triangle.mk (mkBoundedMap a₁ b₁ a₂ b₂ f) g h ∈ distTriang _ := by
  have : (CochainComplex.mappingCone f).IsStrictlyGE (min (a₁ - 1) a₂) :=
    CochainComplex.isStrictlyGE_mappingCone f a₁ a₂ (min (a₁ - 1) a₂) (by omega) (by omega)
  have : (CochainComplex.mappingCone f).IsStrictlyLE (max (b₁ - 1) b₂) :=
    isStrictlyLE_mappingCone f b₁ b₂ (max (b₁ - 1) b₂) (by omega) (by omega)
  let Z := mkBounded (CochainComplex.mappingCone f) (min (a₁ - 1) a₂) (max (b₁ - 1) b₂)
  obtain ⟨g, h, hT⟩ := mappingCone_bounded_distTriang_of_mem R A f
    (mkBounded W₁ a₁ b₁) (mkBounded W₂ a₂ b₂) Z rfl rfl rfl
  refine ⟨Z, rfl, g, h, ?_⟩
  convert hT using 2
  apply ObjectProperty.hom_ext
  change ((HomotopyCategory.quotient _ _).map f) =
    𝟙 _ ≫ (HomotopyCategory.quotient _ _).map f ≫ 𝟙 _
  simp

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
lemma mkBoundedMap_mem_trW_of_cone {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ}
    (a₁ b₁ a₂ b₂ : ℤ) [W₁.IsStrictlyGE a₁] [W₁.IsStrictlyLE b₁]
    [W₂.IsStrictlyGE a₂] [W₂.IsStrictlyLE b₂] (f : W₁ ⟶ W₂)
    (hex : ∀ n : ℤ, (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone f)).ExactAt n) :
    (isAcyclicLattice R A).trW (mkBoundedMap a₁ b₁ a₂ b₂ f) := by
  have : (CochainComplex.mappingCone f).IsStrictlyGE (min (a₁ - 1) a₂) :=
    CochainComplex.isStrictlyGE_mappingCone f a₁ a₂ (min (a₁ - 1) a₂) (by omega) (by omega)
  have : (CochainComplex.mappingCone f).IsStrictlyLE (max (b₁ - 1) b₂) :=
    isStrictlyLE_mappingCone f b₁ b₂ (max (b₁ - 1) b₂) (by omega) (by omega)
  obtain ⟨Z, hZobj, g, h, hT⟩ := mappingCone_bounded_distTriang R A a₁ b₁ a₂ b₂ f
  refine ⟨Z, g, h, hT, ?_⟩
  have hmem := mkBounded_mem_acyclic_of_exact R A (min (a₁ - 1) a₂) (max (b₁ - 1) b₂) hex
  change HomotopyCategory.subcategoryAcyclic (ModuleCat.{u} A)
    (((isLattice R A).ι.mapHomotopyCategory (ComplexShape.up ℤ)).obj Z.obj)
  rw [hZobj]; exact hmem

omit [Module.Free R A] in
/-- Every object of `BoundedLatticeHomotopy R A` admits a morphism in `(isAcyclicLattice R A).trW`
from a strictly bounded complex of lattices. -/
lemma exists_strictlyBounded_trW (X : BoundedLatticeHomotopy R A) :
    ∃ (W : CochainComplex (LatticeCat R A) ℤ) (a b : ℤ)
      (_ : W.IsStrictlyGE a) (_ : W.IsStrictlyLE b)
      (u : mkBounded W a b ⟶ X), (isAcyclicLattice R A).trW u := by
  obtain ⟨hplus, ⟨Y, b, hb, ⟨eY⟩⟩⟩ := X.property
  obtain ⟨a, ha⟩ := (HomotopyCategory.plus_quotient_obj_iff X.obj.as).1 hplus
  have := ha; have := hb
  let q := HomotopyCategory.quotient (LatticeCat R A) (ComplexShape.up ℤ)
  obtain ⟨f, hf⟩ := q.map_surjective eY.inv
  obtain ⟨g, hg⟩ := q.map_surjective eY.hom
  have appL : ∀ {U V : LatticeCat R A} {u v : U ⟶ V}, u = v → ∀ x : U.obj, u.hom x = v.hom x :=
    fun h x => by rw [h]
  have H : Homotopy (f ≫ g) (𝟙 Y) := HomotopyCategory.homotopyOfEq _ _ (by
    rw [CategoryTheory.Functor.map_comp, hf, hg, CategoryTheory.Functor.map_id]
    exact eY.inv_hom_id)
  have hf_lt : ∀ n : ℤ, n < a → f.f n = 0 := fun n hn =>
    (CochainComplex.isZero_of_isStrictlyGE X.obj.as a n hn).eq_of_tgt _ _
  have hYex_lt : ∀ n : ℤ, n < a →
      ∀ z : (Y.X n).obj, (Y.d n (n + 1)).hom z = 0 →
        ∃ y : (Y.X (n - 1)).obj, (Y.d (n - 1) n).hom y = z := by
    intro n hn z hz
    have hc := H.comm n
    have hfg0 : (f ≫ g).f n = 0 := by
      change f.f n ≫ g.f n = 0; rw [hf_lt n hn, zero_comp]
    rw [hfg0, dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from sub_add_cancel n 1)] at hc
    have hcz : (0 : (Y.X n).obj) = (H.hom (n + 1) n).hom ((Y.d n (n + 1)).hom z) +
        (Y.d (n - 1) n).hom ((H.hom n (n - 1)).hom z) + z := appL hc z
    rw [hz, map_zero, zero_add] at hcz
    refine ⟨-((H.hom n (n - 1)).hom z), ?_⟩
    rw [(Y.d (n - 1) n).hom.hom.map_neg]
    exact neg_eq_of_add_eq_zero_right hcz.symm
  have hd_split : ∀ y : (Y.X (a - 1)).obj,
      (Y.d (a - 1) a).hom y =
        (Y.d (a - 1) a).hom (-((H.hom a (a - 1)).hom ((Y.d (a - 1) a).hom y))) := by
    intro y
    have hc := H.comm (a - 1)
    have hfg0 : (f ≫ g).f (a - 1) = 0 := by
      change f.f (a - 1) ≫ g.f (a - 1) = 0; rw [hf_lt (a - 1) (by omega), zero_comp]
    rw [hfg0, dNext_eq _ (show (ComplexShape.up ℤ).Rel (a - 1) a from sub_add_cancel a 1),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (a - 2) (a - 1) by change a - 2 + 1 = a - 1; omega)] at hc
    have hcd := congrArg (· ≫ Y.d (a - 1) a) hc
    simp only [zero_comp, Preadditive.add_comp, Category.assoc,
      Y.d_comp_d, comp_zero, add_zero] at hcd
    have hy : (0 : (Y.X a).obj) =
        (Y.d (a - 1) a).hom ((H.hom a (a - 1)).hom ((Y.d (a - 1) a).hom y)) +
          (Y.d (a - 1) a).hom y := appL hcd y
    rw [(Y.d (a - 1) a).hom.hom.map_neg]
    exact (neg_eq_of_add_eq_zero_right hy.symm).symm
  let pEnd : (Y.X a).obj →ₗ[A] (Y.X a).obj :=
    (Y.d (a - 1) a).hom.hom.comp (-(H.hom a (a - 1)).hom.hom)
  have hp_range : ∀ y : (Y.X (a - 1)).obj, pEnd ((Y.d (a - 1) a).hom y) = (Y.d (a - 1) a).hom y :=
    fun y => (hd_split y).symm
  have hp_idem : ∀ z : (Y.X a).obj, pEnd (pEnd z) = pEnd z := fun z => hp_range _
  have hp_d : ∀ z : (Y.X a).obj, (Y.d a (a + 1)).hom (pEnd z) = 0 :=
    fun z => appL (Y.d_comp_d (a - 1) a (a + 1)) _
  let b' : ℤ := max a b
  have : Y.IsStrictlyLE b' := Y.isStrictlyLE_of_le b b' (le_max_right a b)
  let castSubY : ∀ {n m : ℤ}, m = n → Submodule A (Y.X m).obj → Submodule A (Y.X n).obj :=
    fun h L => h ▸ L
  let Wsub : ∀ n : ℤ, Submodule A (Y.X n).obj := fun n =>
    if n < a then ⊥
    else if hna : n = a then castSubY hna.symm (LinearMap.ker pEnd)
    else ⊤
  have hWd : ∀ n : ℤ, ∀ z ∈ Wsub n, (Y.d n (n + 1)).hom z ∈ Wsub (n + 1) := by
    intro n z hz
    by_cases hn : n < a
    · simp only [Wsub, if_pos hn, Submodule.mem_bot] at hz
      rw [hz, map_zero]; exact Submodule.zero_mem _
    · have h1 : ¬ (n + 1 < a) := by omega
      have h2 : n + 1 ≠ a := by omega
      simp only [Wsub, if_neg h1, dif_neg h2]; exact Submodule.mem_top
  let Wobj : ℤ → LatticeCat R A := fun n =>
    ⟨ModuleCat.of A (Wsub n), lattice_submodule R A (Wsub n)⟩
  let Wd : ∀ n : ℤ, Wobj n ⟶ Wobj (n + 1) := fun n =>
    ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := fun z => ⟨(Y.d n (n + 1)).hom z.1, hWd n z.1 z.2⟩
        map_add' := fun u v => Subtype.ext (map_add _ u.1 v.1)
        map_smul' := fun c u => Subtype.ext (map_smul _ c u.1) })
  let W : CochainComplex (LatticeCat R A) ℤ := CochainComplex.of Wobj Wd (fun n => by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    exact Subtype.ext (appL (Y.d_comp_d n (n + 1) (n + 1 + 1)) z.1))
  have hWge : W.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff W a).2 (fun n hn => by
    have hsub : Subsingleton (Wsub n) := by simp only [Wsub, if_pos hn]; infer_instance
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    exact Subsingleton.elim _ _)
  have hWle : W.IsStrictlyLE b' := (CochainComplex.isStrictlyLE_iff W b').2 (fun n hn => by
    have hz : IsZero (Y.X n) := Y.isZero_of_isStrictlyLE b' n hn
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    exact Subtype.ext (appL (hz.eq_of_src (𝟙 (Y.X n)) 0) z.1))
  let ιMap : W ⟶ Y :=
    { f := fun n => ObjectProperty.homMk (ModuleCat.ofHom (Wsub n).subtype)
      comm' := fun i j hij => by
        cases (show i + 1 = j from hij)
        have hd : W.d i (i + 1) = Wd i := CochainComplex.of_d Wobj Wd i
        rw [hd]; rfl }
  -- Show Cone(ιMap) is exact at every n
  have hConeEx : ∀ n : ℤ, (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone ιMap)).ExactAt n := by
    apply mappingCone_acyclic_of_elem R A ιMap
    intro n w y _ hfy
    change w.1 + (Y.d n (n + 1)).hom y = 0 at hfy
    have hdy : (Y.d n (n + 1)).hom y = -w.1 := eq_neg_of_add_eq_zero_right hfy
    by_cases hlt : n < a - 1
    · have hw0 : w = 0 := Subtype.ext (by
        have hn1 : n + 1 < a := by omega
        simpa [Wsub, if_pos hn1] using w.2)
      have hdy0 : (Y.d n (n + 1)).hom y = 0 := by rw [hdy, hw0]; exact neg_zero
      obtain ⟨y₀, hy₀⟩ := hYex_lt n (by omega) y hdy0
      refine ⟨0, y₀, by simp [hw0], by simpa using hy₀⟩
    · by_cases heq : n = a - 1
      · have hna : n + 1 = a := by omega
        have hw0 : w = 0 := Subtype.ext (by
          have hw2 : w.1 ∈ Wsub (n + 1) := w.2
          have hwy : w.1 = (Y.d n (n + 1)).hom (-y) := by
            rw [(Y.d n (n + 1)).hom.hom.map_neg, hdy, neg_neg]
          have haux : ∀ (s t : ℤ), s = a - 1 → t = a → ∀ (u : (Y.X s).obj) (x : (Y.X t).obj),
              x ∈ Wsub t → x = (Y.d s t).hom u → x = 0 := by
            intro s t hs ht u x hx1 hx2; subst s; subst t
            have hlt' : ¬ (a < a) := lt_irrefl a
            have hp0 : pEnd x = 0 := by simpa [Wsub, if_neg hlt', castSubY] using hx1
            rw [hx2, ← hp_range u, ← hx2, hp0]
          exact haux n (n + 1) heq hna (-y) w.1 hw2 hwy)
        have hdy0 : (Y.d n (n + 1)).hom y = 0 := by rw [hdy, hw0]; exact neg_zero
        obtain ⟨y₀, hy₀⟩ := hYex_lt n (by omega) y hdy0
        refine ⟨0, y₀, by simp [hw0], by simpa using hy₀⟩
      · by_cases hna : n = a
        · subst n
          let y₀ : (Y.X (a - 1)).obj := -((H.hom a (a - 1)).hom y)
          let w₀val : (Y.X a).obj := y - pEnd y
          have hw₀mem : w₀val ∈ Wsub a := by
            have hlt' : ¬ (a < a) := lt_irrefl a
            simp only [Wsub, if_neg hlt', castSubY]
            exact (pEnd.map_sub y (pEnd y)).trans (sub_eq_zero.2 (hp_idem y).symm)
          refine ⟨⟨w₀val, hw₀mem⟩, y₀, ?_, ?_⟩
          · apply Subtype.ext
            have hd : W.d a (a + 1) = Wd a := CochainComplex.of_d Wobj Wd a
            change -(((W.d a (a + 1)).hom ⟨w₀val, hw₀mem⟩).1) = w.1
            rw [hd]
            have hsub : (Y.d a (a + 1)).hom (y - pEnd y) = (Y.d a (a + 1)).hom y := by
              have hm : (Y.d a (a + 1)).hom (y - pEnd y) =
                  (Y.d a (a + 1)).hom y - (Y.d a (a + 1)).hom (pEnd y) :=
                (Y.d a (a + 1)).hom.hom.map_sub y (pEnd y)
              rw [hm, hp_d, sub_zero]
            change -((Y.d a (a + 1)).hom (y - pEnd y)) = w.1
            rw [hsub, hdy, neg_neg]
          · change (y - pEnd y) + pEnd y = y
            exact sub_add_cancel y (pEnd y)
        · have hmem : y ∈ Wsub n := by
            have h1 : ¬ (n < a) := by omega
            simp [Wsub, if_neg h1, dif_neg hna]
          refine ⟨⟨y, hmem⟩, 0, ?_, by change y + (Y.d (n - 1) n).hom 0 = y; rw [map_zero, add_zero]⟩
          apply Subtype.ext
          have hd : W.d n (n + 1) = Wd n := CochainComplex.of_d Wobj Wd n
          change -(((W.d n (n + 1)).hom ⟨y, hmem⟩).1) = w.1
          rw [hd]
          change -((Y.d n (n + 1)).hom y) = w.1
          rw [hdy, neg_neg]
  -- Helper: if `ι : W ⟶ Y` has acyclic cone and `eY : X.obj ≅ q.obj Y`, then
  -- `q.map ι ≫ eY.inv : mkBounded W a b' ⟶ X` lies in `(isAcyclicLattice R A).trW`.
  let u : mkBounded W a b' ⟶ X := ObjectProperty.homMk (q.map ιMap ≫ eY.inv)
  have hmem : (isAcyclicLattice R A).trW u := by
    obtain ⟨Z, gZ, hZ, hTZ⟩ := Pretriangulated.distinguished_cocone_triangle u
    refine ⟨Z, gZ, hZ, hTZ, ?_⟩
    have hT₁ := (homotopyBounded (LatticeCat R A)).ι.map_distinguished _ hTZ
    have hT₂ := HomotopyCategory.mappingCone_triangleh_distinguished ιMap
    have htriIso := Pretriangulated.isoTriangleOfIso₁₂ _ _ hT₁ hT₂ (Iso.refl _) eY (by
      change (q.map ιMap ≫ eY.inv) ≫ eY.hom = 𝟙 _ ≫ q.map ιMap
      simp)
    let eZ : Z.obj ≅ q.obj (CochainComplex.mappingCone ιMap) :=
      (Pretriangulated.Triangle.π₃).mapIso htriIso
    let _ : (isLattice R A).ι.Additive := {}
    let I := (isLattice R A).ι.mapHomotopyCategory (ComplexShape.up ℤ)
    have hconeMem : HomotopyCategory.subcategoryAcyclic (ModuleCat.{u} A)
        (I.obj (q.obj (CochainComplex.mappingCone ιMap))) :=
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt
        (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (CochainComplex.mappingCone ιMap))).2 hConeEx
    exact (HomotopyCategory.subcategoryAcyclic (ModuleCat.{u} A)).prop_of_iso
      (I.mapIso eZ.symm) hconeMem
  exact ⟨W, a, b', hWge, hWle, u, hmem⟩

omit [Module.Free R A] in
lemma exists_strictlyBounded_iso (X : BoundedLatticeHomotopy R A) :
    ∃ (W : CochainComplex (LatticeCat R A) ℤ) (a b : ℤ)
      (_ : W.IsStrictlyGE a) (_ : W.IsStrictlyLE b),
      Nonempty ((isAcyclicLattice R A).trW.Q.obj (mkBounded W a b) ≅
        (isAcyclicLattice R A).trW.Q.obj X) := by
  obtain ⟨W, a, b, hge, hle, u, hu⟩ := exists_strictlyBounded_trW R A X
  have : IsIso ((isAcyclicLattice R A).trW.Q.map u) :=
    Localization.inverts (isAcyclicLattice R A).trW.Q (isAcyclicLattice R A).trW u hu
  exact ⟨W, a, b, hge, hle, ⟨asIso ((isAcyclicLattice R A).trW.Q.map u)⟩⟩

omit [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
/-- A degreewise short exact sequence of strictly bounded lattice complexes gives a distinguished
triangle in `BoundedLatticeDerived R A`. -/
lemma ses_mem_isRTorsion {W' W C : CochainComplex (LatticeCat R A) ℤ} (a b : ℤ)
    [W'.IsStrictlyGE a] [W'.IsStrictlyLE b]
    [W.IsStrictlyGE a] [W.IsStrictlyLE b]
    [C.IsStrictlyGE a] [C.IsStrictlyLE b]
    (ι : W' ⟶ W) (π : W ⟶ C) (hcomp : ι ≫ π = 0)
    (hinj : ∀ n : ℤ, Function.Injective (ι.f n).hom)
    (hsurj : ∀ n : ℤ, Function.Surjective (π.f n).hom)
    (hex : ∀ n : ℤ, ∀ x : (W.X n).obj, (π.f n).hom x = 0 →
      ∃ y : (W'.X n).obj, (ι.f n).hom y = x)
    (hW' : isRTorsion R (BoundedLatticeDerived R A)
      ((isAcyclicLattice R A).trW.Q.obj (mkBounded W' a b)))
    (hC : isRTorsion R (BoundedLatticeDerived R A)
      ((isAcyclicLattice R A).trW.Q.obj (mkBounded C a b))) :
    isRTorsion R (BoundedLatticeDerived R A)
      ((isAcyclicLattice R A).trW.Q.obj (mkBounded W a b)) := by
  have hcomp_n : ∀ n : ℤ, ι.f n ≫ π.f n = 0 := fun n => by
    change (ι ≫ π).f n = 0; rw [hcomp]; rfl
  let M := CochainComplex.mappingCone ι
  let fstI : ∀ (p q : ℤ), p + 1 = q → (M.X p ⟶ W'.X q) :=
    fun p q hpq => (CochainComplex.mappingCone.fst ι).1.v p q hpq
  let sndI : ∀ n : ℤ, M.X n ⟶ W.X n :=
    fun n => (CochainComplex.mappingCone.snd ι).v n n (add_zero n)
  let inlI : ∀ (p q : ℤ), p + 1 = q → (W'.X q ⟶ M.X p) :=
    fun p q hpq => (CochainComplex.mappingCone.inl ι).v q p (by omega)
  let inrI : ∀ n : ℤ, W.X n ⟶ M.X n :=
    fun n => (CochainComplex.mappingCone.inr ι).f n
  have appEq : ∀ {X Y : LatticeCat R A} {u v : X ⟶ Y}, u = v → ∀ x : X.obj, u.hom x = v.hom x :=
    fun h x => by rw [h]
  have : M.IsStrictlyGE (min (a - 1) a) :=
    CochainComplex.isStrictlyGE_mappingCone ι a a (min (a - 1) a) (by omega) (by omega)
  have : M.IsStrictlyLE (max (b - 1) b) :=
    isStrictlyLE_mappingCone ι b b (max (b - 1) b) (by omega) (by omega)
  let ψ : M ⟶ C :=
    { f := fun n => sndI n ≫ π.f n
      comm' := fun i j hij => by
        cases (show i + 1 = j from hij)
        symm
        calc M.d i (i + 1) ≫ (sndI (i + 1) ≫ π.f (i + 1))
            = (M.d i (i + 1) ≫ sndI (i + 1)) ≫ π.f (i + 1) := (Category.assoc _ _ _).symm
          _ = (fstI i (i + 1) rfl ≫ ι.f (i + 1) + sndI i ≫ W.d i (i + 1)) ≫ π.f (i + 1) := by
              rw [CochainComplex.mappingCone.d_snd_v ι i (i + 1) rfl]
          _ = sndI i ≫ (W.d i (i + 1) ≫ π.f (i + 1)) := by
              rw [Preadditive.add_comp, Category.assoc, hcomp_n (i + 1), comp_zero, zero_add,
                Category.assoc]
          _ = (sndI i ≫ π.f i) ≫ C.d i (i + 1) := by rw [← π.comm, Category.assoc] }
  have hψcone : ∀ n : ℤ, (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone ψ)).ExactAt n := by
    apply mappingCone_acyclic_of_elem R A ψ
    intro n m c hdm hψc
    let u : (W'.X (n + 2)).obj := (fstI (n + 1) (n + 2) (by omega)).hom m
    let v : (W.X (n + 1)).obj := (sndI (n + 1)).hom m
    have hdv : (ι.f (n + 2)).hom u + (W.d (n + 1) (n + 2)).hom v = 0 := by
      have hv := appEq (CochainComplex.mappingCone.d_snd_v ι (n + 1) (n + 2) (by omega)) m
      change (sndI (n + 2)).hom ((M.d (n + 1) (n + 2)).hom m) =
        (ι.f (n + 2)).hom u + (W.d (n + 1) (n + 2)).hom v at hv
      rw [hdm, map_zero] at hv; exact hv.symm
    have hπv : (π.f (n + 1)).hom v + (C.d n (n + 1)).hom c = 0 := hψc
    obtain ⟨v₀, hv₀⟩ := hsurj n c
    have hπdiff : (π.f (n + 1)).hom (v + (W.d n (n + 1)).hom v₀) = 0 := by
      have hcomm : (π.f (n + 1)).hom ((W.d n (n + 1)).hom v₀) =
          (C.d n (n + 1)).hom ((π.f n).hom v₀) := (appEq (π.comm n (n + 1)) v₀).symm
      rw [(π.f (n + 1)).hom.hom.map_add, hcomm, hv₀]; exact hπv
    obtain ⟨u₀, hu₀⟩ := hex (n + 1) _ hπdiff
    have hdu₀ : -(W'.d (n + 1) (n + 2)).hom u₀ = u := by
      apply hinj (n + 2)
      rw [map_neg]
      have hcomm : (ι.f (n + 2)).hom ((W'.d (n + 1) (n + 2)).hom u₀) =
          (W.d (n + 1) (n + 2)).hom ((ι.f (n + 1)).hom u₀) :=
        (appEq (ι.comm (n + 1) (n + 2)) u₀).symm
      have hdd : (W.d (n + 1) (n + 2)).hom ((W.d n (n + 1)).hom v₀) = 0 :=
        appEq (W.d_comp_d n (n + 1) (n + 2)) v₀
      rw [hcomm, hu₀, map_add, hdd, add_zero]
      exact neg_eq_of_add_eq_zero_left hdv
    let m₀ : (M.X n).obj := (inlI n (n + 1) rfl).hom u₀ + (inrI n).hom (-v₀)
    have hfst₀ : (fstI n (n + 1) rfl).hom m₀ = u₀ := by
      have h1 := appEq (CochainComplex.mappingCone.inl_v_fst_v ι (n + 1) n rfl) u₀
      have h2 := appEq (by simp [inrI, fstI] : inrI n ≫ fstI n (n + 1) rfl = 0) (-v₀)
      change (fstI n (n + 1) rfl).hom.hom ((inlI n (n + 1) rfl).hom u₀ + (inrI n).hom (-v₀)) = u₀
      rw [map_add]; exact (congrArg₂ (· + ·) h1 h2).trans (add_zero u₀)
    have hsnd₀ : (sndI n).hom m₀ = -v₀ := by
      have h1 := appEq (by simp [inlI, sndI] : inlI n (n + 1) rfl ≫ sndI n = 0) u₀
      have h2 := appEq (CochainComplex.mappingCone.inr_f_snd_v ι n) (-v₀)
      change (sndI n).hom.hom ((inlI n (n + 1) rfl).hom u₀ + (inrI n).hom (-v₀)) = -v₀
      rw [map_add]; exact (congrArg₂ (· + ·) h1 h2).trans (zero_add (-v₀))
    refine ⟨-m₀, 0, ?_, ?_⟩
    · rw [map_neg, neg_neg]
      have hf1 : (fstI (n + 1) (n + 2) (by omega)).hom ((M.d n (n + 1)).hom m₀) = u := by
        have hv : (fstI (n + 1) (n + 2) (by omega)).hom ((M.d n (n + 1)).hom m₀) =
            -((W'.d (n + 1) (n + 2)).hom ((fstI n (n + 1) rfl).hom m₀)) :=
          appEq (CochainComplex.mappingCone.d_fst_v ι n (n + 1) (n + 2) rfl (by omega)) m₀
        rw [hv, hfst₀, hdu₀]
      have hf2 : (sndI (n + 1)).hom ((M.d n (n + 1)).hom m₀) = v := by
        have hv : (sndI (n + 1)).hom ((M.d n (n + 1)).hom m₀) =
            (ι.f (n + 1)).hom ((fstI n (n + 1) rfl).hom m₀) +
              (W.d n (n + 1)).hom ((sndI n).hom m₀) :=
          appEq (CochainComplex.mappingCone.d_snd_v ι n (n + 1) rfl) m₀
        rw [hv, hfst₀, hsnd₀, hu₀, map_neg, add_neg_cancel_right]
      have hdec : ∀ t : (M.X (n + 1)).obj,
          (inlI (n + 1) (n + 2) (by omega)).hom ((fstI (n + 1) (n + 2) (by omega)).hom t) +
            (inrI (n + 1)).hom ((sndI (n + 1)).hom t) = t :=
        fun t => appEq (CochainComplex.mappingCone.id_X ι (n + 1) (n + 2) (by omega)) t
      rw [← hdec ((M.d n (n + 1)).hom m₀), ← hdec m, hf1, hf2]
    · change (π.f n).hom ((sndI n).hom (-m₀)) + (C.d (n - 1) n).hom 0 = c
      rw [map_zero, add_zero, map_neg, hsnd₀, neg_neg, hv₀]
  let Q := (isAcyclicLattice R A).trW.Q
  have hψtrW := mkBoundedMap_mem_trW_of_cone R A (min (a - 1) a) (max (b - 1) b) a b ψ hψcone
  have : IsIso (Q.map (mkBoundedMap (min (a - 1) a) (max (b - 1) b) a b ψ)) :=
    Localization.inverts Q (isAcyclicLattice R A).trW _ hψtrW
  have hM : isRTorsion R (BoundedLatticeDerived R A)
      (Q.obj (mkBounded M (min (a - 1) a) (max (b - 1) b))) :=
    (isRTorsion R (BoundedLatticeDerived R A)).prop_of_iso
      (asIso (Q.map (mkBoundedMap (min (a - 1) a) (max (b - 1) b) a b ψ))).symm hC
  obtain ⟨Z, hZobj, g, h, hT⟩ := mappingCone_bounded_distTriang R A a b a b ι
  have eZM : Z ≅ mkBounded M (min (a - 1) a) (max (b - 1) b) :=
    (homotopyBounded (LatticeCat R A)).fullyFaithfulι.preimageIso (eqToIso hZobj)
  have hZ : isRTorsion R (BoundedLatticeDerived R A) (Q.obj Z) :=
    (isRTorsion R (BoundedLatticeDerived R A)).prop_of_iso (Q.mapIso eZM).symm hM
  exact (isRTorsion R (BoundedLatticeDerived R A)).ext_of_isTriangulatedClosed₂ _
    (Q.map_distinguished _ hT) hW' hZ

omit [Module.Free R A] in
/-- Main torsion lemma: if `W` is strictly bounded in `L_A` and `K ⊗[R] W` is acyclic, then `W` is
`R`-torsion in `BoundedLatticeDerived R A`. -/
lemma isRTorsion_of_extComplex_acyclic :
    ∀ (k : ℕ) (a : ℤ) (W : CochainComplex (LatticeCat R A) ℤ)
      [W.IsStrictlyGE a] [W.IsStrictlyLE (a + k)],
      (∀ n : ℤ,
        (letI : IsNoetherianRing (K ⊗[R] A) := IsNoetherianRing.of_finite K (K ⊗[R] A)
         (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W).ExactAt n)) →
      isRTorsion R (BoundedLatticeDerived R A)
        ((isAcyclicLattice R A).trW.Q.obj (mkBounded W a (a + k))) := by
  intro k
  induction k with
  | zero =>
    intro a W hge hle hac
    have hex : ∀ n : ℤ,
        (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj W).ExactAt n := by
      intro n
      rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro x _
      by_cases hna : n = a
      · subst n
        have hdx : (W.d a (a + 1)).hom x = 0 := by
          have hz : IsZero (W.X (a + 1)) := W.isZero_of_isStrictlyLE (a + (0 : ℕ)) (a + 1) (by omega)
          have h0 : W.d a (a + 1) = 0 := hz.eq_of_tgt _ _
          rw [h0]; rfl
        obtain ⟨s, hs, y, hy⟩ := (extComplex_exactAt_iff R K A W a).1 (hac a) x hdx
        have hz : IsZero (W.X (a - 1)) := W.isZero_of_isStrictlyGE a (a - 1) (by omega)
        have hd0 : W.d (a - 1) a = 0 := hz.eq_of_src _ _
        rw [hd0] at hy
        let MRa := (ModuleCat.restrictScalars (algebraMap R A)).obj (W.X a).obj
        have hsx : (s • (x : MRa)) = 0 := hy.symm
        have : Module.Free R MRa := (W.X a).property.2
        let b := Module.Free.chooseBasis R MRa
        have hx0 : (x : MRa) = 0 := b.ext_elem (fun i => by
          let fi : MRa →ₗ[R] R := b.coord i
          have hc : fi (s • (x : MRa)) = 0 := by rw [hsx]; exact fi.map_zero
          have hsm : fi (s • (x : MRa)) = s * fi (x : MRa) :=
            (fi.map_smul s (x : MRa)).trans (smul_eq_mul s _)
          rw [hsm] at hc
          have hfi : b.repr (x : MRa) i = 0 := (mul_eq_zero.1 hc).resolve_left hs
          have hz0 : b.repr (0 : MRa) i = 0 := by rw [LinearEquiv.map_zero]; rfl
          exact hfi.trans hz0.symm)
        have hx0' : x = 0 := hx0
        exact ⟨0, by rw [hx0']; exact map_zero _⟩
      · have hz : IsZero (W.X n) := by
          by_cases hlt : n < a
          · exact W.isZero_of_isStrictlyGE a n hlt
          · exact W.isZero_of_isStrictlyLE (a + (0 : ℕ)) n (by omega)
        have h0 : 𝟙 (W.X n) = 0 := hz.eq_of_src _ _
        have hx0 : x = 0 := by
          change ((isLattice R A).ι.map (𝟙 (W.X n))).hom x = 0; rw [h0]; rfl
        exact ⟨0, by rw [hx0]; exact map_zero _⟩
    have hacyc : isAcyclicLattice R A (mkBounded W a (a + (0 : ℕ))) :=
      mkBounded_mem_acyclic_of_exact R A a (a + (0 : ℕ)) hex
    have h0trW : (isAcyclicLattice R A).trW (0 : (0 : BoundedLatticeHomotopy R A) ⟶
        mkBounded W a (a + (0 : ℕ))) :=
      zero_to_mem_trW (isAcyclicLattice R A) hacyc
    have : IsIso ((isAcyclicLattice R A).trW.Q.map
        (0 : (0 : BoundedLatticeHomotopy R A) ⟶ mkBounded W a (a + (0 : ℕ)))) :=
      Localization.inverts (isAcyclicLattice R A).trW.Q _ _ h0trW
    have hz : IsZero ((isAcyclicLattice R A).trW.Q.obj (mkBounded W a (a + (0 : ℕ)))) :=
      IsZero.of_iso (Functor.map_isZero _ (isZero_zero _))
        (asIso ((isAcyclicLattice R A).trW.Q.map
          (0 : (0 : BoundedLatticeHomotopy R A) ⟶ mkBounded W a (a + (0 : ℕ))))).symm
    exact ⟨1, one_ne_zero, hz.eq_of_src _ _⟩
  | succ k ih =>
    intro a W hge hle hac
    classical
    let m : ℤ := a + ↑(k + 1)
    have hm_eq : a + ↑(k + 1) = m := rfl
    have hm1 : m - 1 = a + ↑k := by omega
    -- Image and kernel of W.d (m - 1) m
    let Im : Submodule A (W.X m).obj := LinearMap.range (W.d (m - 1) m).hom.hom
    let Ker : Submodule A (W.X (m - 1)).obj := LinearMap.ker (W.d (m - 1) m).hom.hom
    -- Find nonzero r : R with r • W.X m ⊆ Im
    have hpt : ∀ x : (W.X m).obj, ∃ s : R, s ≠ 0 ∧ algebraMap R A s • x ∈ Im := by
      intro x
      have hdx : (W.d m (m + 1)).hom x = 0 := by
        have hz : IsZero (W.X (m + 1)) := W.isZero_of_isStrictlyLE m (m + 1) (by omega)
        have hd0 : W.d m (m + 1) = 0 := hz.eq_of_tgt _ _
        rw [hd0]; rfl
      obtain ⟨s, hs, y, hy⟩ := (extComplex_exactAt_iff R K A W m).1 (hac m) x hdx
      exact ⟨s, hs, y, hy⟩
    choose sM hsM hM using hpt
    have : Module.Finite A (W.X m).obj := (W.X m).property.1
    obtain ⟨gen, hgen⟩ := (Module.Finite.fg_top (R := A) (M := (W.X m).obj))
    let r : R := ∏ g ∈ gen, sM g
    have hr : r ≠ 0 := Finset.prod_ne_zero_iff.2 (fun g _ => hsM g)
    have hrIm : ∀ x : (W.X m).obj, algebraMap R A r • x ∈ Im := by
      intro x
      have hx : x ∈ Submodule.span A (gen : Set (W.X m).obj) := hgen ▸ Submodule.mem_top
      refine Submodule.span_induction (fun g hg => ?_) (by simp)
        (fun u v _ _ hu hv => by rw [smul_add]; exact Im.add_mem hu hv)
        (fun c u _ hu => by
          rw [← mul_smul, Algebra.commutes, mul_smul]; exact Im.smul_mem c hu) hx
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem sM hg
      have hrg : r = sM g * q := hq
      rw [hrg, mul_comm, map_mul, mul_smul]
      exact Im.smul_mem (algebraMap R A q) (hM g)
    -- Build 2-term complex C concentrated in m - 1, m
    have appL : ∀ {U V : LatticeCat R A} {u v : U ⟶ V}, u = v → ∀ x : U.obj, u.hom x = v.hom x :=
      fun h x => by rw [h]
    let ImL : LatticeCat R A := ⟨ModuleCat.of A Im, lattice_submodule R A Im⟩
    let Z0 : LatticeCat R A := ⟨ModuleCat.of A PUnit.{u + 1},
      let _ : Subsingleton ((ModuleCat.restrictScalars (algebraMap R A)).obj
          (ModuleCat.of A PUnit.{u + 1})) := inferInstanceAs (Subsingleton PUnit.{u + 1})
      ⟨inferInstance, Module.Free.of_subsingleton R _⟩⟩
    have hZ0 : IsZero Z0 := by
      rw [IsZero.iff_id_eq_zero]
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact Subsingleton.elim _ _
    let Cobj : ℤ → LatticeCat R A := fun n =>
      if n = m - 1 then ImL else if n = m then W.X m else Z0
    have hCm1 : Cobj (m - 1) = ImL := if_pos rfl
    have hCm : Cobj m = W.X m := by
      have hne : m ≠ m - 1 := by omega
      simp only [Cobj, if_neg hne, ↓reduceIte]
    let subHom : ImL ⟶ W.X m := ObjectProperty.homMk (ModuleCat.ofHom Im.subtype)
    let Cd : ∀ n : ℤ, Cobj n ⟶ Cobj (n + 1) := fun n =>
      if hn : n = m - 1 then
        eqToHom (by rw [hn, hCm1]) ≫ subHom ≫
          eqToHom (show W.X m = Cobj (n + 1) by
            have hnm : n + 1 = m := by omega
            rw [hnm, hCm])
      else 0
    let C : CochainComplex (LatticeCat R A) ℤ := CochainComplex.of Cobj Cd (fun n => by
      by_cases hn : n = m - 1
      · have hn1 : n + 1 ≠ m - 1 := by omega
        simp [Cd, hn1]
      · simp [Cd, hn])
    have hCge : C.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff C a).2 (fun n hn => by
      have h1 : n ≠ m - 1 := by omega
      have h2 : n ≠ m := by omega
      change IsZero (Cobj n); simp only [Cobj, if_neg h1, if_neg h2]; exact hZ0)
    have hCle : C.IsStrictlyLE m := (CochainComplex.isStrictlyLE_iff C m).2 (fun n hn => by
      have h1 : n ≠ m - 1 := by omega
      have h2 : n ≠ m := by omega
      change IsZero (Cobj n); simp only [Cobj, if_neg h1, if_neg h2]; exact hZ0)
    have hC_d : ∀ (i j : ℤ) (hi : i = m - 1) (hj : j = m),
        C.d i j = eqToHom (show C.X i = ImL by change Cobj i = ImL; rw [hi, hCm1]) ≫
          subHom ≫ eqToHom (show W.X m = C.X j by change W.X m = Cobj j; rw [hj, hCm]) := by
      intro i j hi hj
      have hij : i + 1 = j := by omega
      cases hij
      have hd : C.d i (i + 1) = Cd i := CochainComplex.of_d Cobj Cd i
      rw [hd]; simp [Cd, dif_pos hi]
    -- Show r • 𝟙 C is null-homotopic!
    let rBack : W.X m ⟶ ImL := ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := fun x => ⟨algebraMap R A r • x, hrIm x⟩
        map_add' := fun u v => Subtype.ext (smul_add _ u v)
        map_smul' := fun c u => Subtype.ext (by
          dsimp; rw [← mul_smul, Algebra.commutes, mul_smul]) })
    have hsr : subHom ≫ rBack = r • 𝟙 ImL := by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    have hrs : rBack ≫ subHom = r • 𝟙 (W.X m) := by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    have hChom : Nonempty (Homotopy (r • 𝟙 C) 0) := by
      let hfn : ∀ p q : ℤ, C.X p ⟶ C.X q := fun p q =>
        if hp : p = m then
          if hq : q = m - 1 then
            eqToHom (show C.X p = W.X m by change Cobj p = W.X m; rw [hp, hCm]) ≫
              rBack ≫ eqToHom (show ImL = C.X q by change ImL = Cobj q; rw [hq, hCm1])
          else 0
        else 0
      refine ⟨{
        hom := hfn
        zero := fun p q hpq => by
          by_cases hp : p = m
          · have hq : q ≠ m - 1 := by change ¬ (q + 1 = p) at hpq; omega
            simp [hfn, hp, hq]
          · simp [hfn, hp]
        comm := fun p => by
          simp only [HomologicalComplex.zero_f_apply, add_zero,
            dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
            prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1)]
          by_cases hp1 : p = m - 1
          · have hpm : p ≠ m := by omega
            have hp1m : p + 1 = m := by omega
            have hprev : hfn p (p - 1) = 0 := by simp [hfn, hpm]
            rw [hprev, zero_comp, add_zero, hC_d p (p + 1) hp1 hp1m]
            simp only [hfn, dif_pos hp1m, dif_pos hp1, Category.assoc, eqToHom_trans_assoc,
              eqToHom_refl, Category.id_comp]
            rw [← Category.assoc subHom, hsr, Linear.smul_comp, Linear.comp_smul,
              Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl
          · by_cases hpm : p = m
            · have hne : p + 1 ≠ m := by omega
              have hpm1 : p - 1 = m - 1 := by omega
              have hnext : hfn (p + 1) p = 0 := by simp [hfn, hne]
              rw [hnext, comp_zero, zero_add, hC_d (p - 1) p hpm1 hpm]
              simp only [hfn, dif_pos hpm, dif_pos hpm1, Category.assoc, eqToHom_trans_assoc,
                eqToHom_refl, Category.id_comp]
              rw [← Category.assoc rBack, hrs, Linear.smul_comp, Linear.comp_smul,
                Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl
            · have hz : IsZero (C.X p) := by
                change IsZero (Cobj p); simp only [Cobj, if_neg hp1, if_neg hpm]; exact hZ0
              exact hz.eq_of_src _ _ }⟩
    have hC_tors : isRTorsion R (BoundedLatticeDerived R A)
        ((isAcyclicLattice R A).trW.Q.obj (mkBounded C a m)) := by
      refine ⟨r, hr, ?_⟩
      have h0 : mkBoundedMap a m a m (r • 𝟙 C) = 0 := by
        apply ObjectProperty.hom_ext
        change (HomotopyCategory.quotient _ _).map (r • 𝟙 C) =
          (HomotopyCategory.quotient _ _).map 0
        exact HomotopyCategory.eq_of_homotopy _ _ hChom.some
      have heq : r • 𝟙 ((isAcyclicLattice R A).trW.Q.obj (mkBounded C a m)) =
          (isAcyclicLattice R A).trW.Q.map (mkBoundedMap a m a m (r • 𝟙 C)) := by
        rw [← CategoryTheory.Functor.map_id, ← Functor.Linear.map_smul]; rfl
      rw [heq, h0, CategoryTheory.Functor.map_zero]
    -- Build truncated complex W' concentrated in [a, m - 1]
    let castSubW : ∀ {s t : ℤ}, s = t → Submodule A (W.X s).obj → Submodule A (W.X t).obj :=
      fun h L => h ▸ L
    let W'sub : ∀ n : ℤ, Submodule A (W.X n).obj := fun n =>
      if n < m - 1 then ⊤
      else if hn : n = m - 1 then castSubW hn.symm Ker
      else ⊥
    have hW'd : ∀ n : ℤ, ∀ x ∈ W'sub n, (W.d n (n + 1)).hom x ∈ W'sub (n + 1) := by
      intro n x hx
      by_cases h1 : n + 1 < m - 1
      · simp [W'sub, if_pos h1]
      · by_cases h2 : n + 1 = m - 1
        · have haux : ∀ t : ℤ, t = m - 1 → (W.d n t).hom x ∈ W'sub t := by
            rintro _ rfl
            have hlt : ¬ (m - 1 < m - 1) := lt_irrefl _
            simp only [W'sub, if_neg hlt, castSubW, Ker]
            exact appL (W.d_comp_d n (m - 1) m) x
          exact haux (n + 1) h2
        · have hn1 : ¬ (n < m - 1) := by omega
          by_cases hn2 : n = m - 1
          · subst n
            have hlt' : ¬ (m - 1 < m - 1) := lt_irrefl _
            have hdx0 : (W.d (m - 1) m).hom x = 0 := by
              simpa [W'sub, if_neg hlt', castSubW, Ker] using hx
            have haux : ∀ t : ℤ, t = m → (W.d (m - 1) t).hom x ∈ W'sub t := by
              rintro _ rfl; rw [hdx0]; exact Submodule.zero_mem _
            exact haux (m - 1 + 1) (by omega)
          · simp only [W'sub, if_neg hn1, dif_neg hn2, Submodule.mem_bot] at hx
            rw [hx, map_zero]; exact Submodule.zero_mem _
    let W'obj : ℤ → LatticeCat R A := fun n =>
      ⟨ModuleCat.of A (W'sub n), lattice_submodule R A (W'sub n)⟩
    let W'd : ∀ n : ℤ, W'obj n ⟶ W'obj (n + 1) := fun n =>
      ObjectProperty.homMk (ModuleCat.ofHom
        { toFun := fun x => ⟨(W.d n (n + 1)).hom x.1, hW'd n x.1 x.2⟩
          map_add' := fun u v => Subtype.ext (map_add _ u.1 v.1)
          map_smul' := fun c u => Subtype.ext (map_smul _ c u.1) })
    let W' : CochainComplex (LatticeCat R A) ℤ := CochainComplex.of W'obj W'd (fun n => by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact Subtype.ext (appL (W.d_comp_d n (n + 1) (n + 1 + 1)) x.1))
    have hW'ge : W'.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff W' a).2 (fun n hn => by
      have hz : IsZero (W.X n) := W.isZero_of_isStrictlyGE a n hn
      rw [IsZero.iff_id_eq_zero]
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact Subtype.ext (appL (hz.eq_of_src (𝟙 (W.X n)) 0) x.1))
    have hW'le_k : W'.IsStrictlyLE (a + ↑k) :=
      (CochainComplex.isStrictlyLE_iff W' (a + ↑k)).2 (fun n hn => by
        have h1 : ¬ (n < m - 1) := by omega
        have h2 : n ≠ m - 1 := by omega
        have hsub : Subsingleton (W'sub n) := by
          simp only [W'sub, if_neg h1, dif_neg h2]; infer_instance
        rw [IsZero.iff_id_eq_zero]
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact Subsingleton.elim _ _)
    have hW'le : W'.IsStrictlyLE m := W'.isStrictlyLE_of_le (a + ↑k) m (by omega)
    -- Show K ⊗ W' is acyclic
    have hW'ac : ∀ n : ℤ,
        (letI : IsNoetherianRing (K ⊗[R] A) := IsNoetherianRing.of_finite K (K ⊗[R] A)
         (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W').ExactAt n) := by
      intro n
      rw [extComplex_exactAt_iff]
      intro x hx
      have hdx : (W.d n (n + 1)).hom x.1 = 0 := by
        have hv : ((W'.d n (n + 1)).hom x).1 = 0 := congrArg Subtype.val hx
        have hd : W'.d n (n + 1) = W'd n := CochainComplex.of_d W'obj W'd n
        rwa [hd] at hv
      by_cases hlt : n < m - 1
      · obtain ⟨s, hs, y, hy⟩ := (extComplex_exactAt_iff R K A W n).1 (hac n) x.1 hdx
        have hym : y ∈ W'sub (n - 1) := by
          have h1 : n - 1 < m - 1 := by omega
          simp [W'sub, if_pos h1]
        refine ⟨s, hs, ⟨y, hym⟩, Subtype.ext ?_⟩
        have hval : ((W'.d (n - 1) n).hom ⟨y, hym⟩).1 = (W.d (n - 1) n).hom y := by
          have haux : ∀ (t : ℤ), n - 1 + 1 = t →
              ((W'.d (n - 1) t).hom ⟨y, hym⟩).1 = (W.d (n - 1) t).hom y := by
            rintro _ rfl
            have hd : W'.d (n - 1) (n - 1 + 1) = W'd (n - 1) :=
              CochainComplex.of_d W'obj W'd (n - 1)
            rw [hd]; rfl
          exact haux n (by omega)
        rw [hval]; exact hy
      · by_cases heq : n = m - 1
        · subst n
          have hlt' : ¬ (m - 1 < m - 1) := lt_irrefl _
          have hdxm : (W.d (m - 1) m).hom x.1 = 0 := by
            simpa [W'sub, if_neg hlt', castSubW, Ker] using x.2
          have hdxm' : (W.d (m - 1) (m - 1 + 1)).hom x.1 = 0 := by
            have haux : ∀ t : ℤ, t = m → (W.d (m - 1) t).hom x.1 = 0 := by
              rintro _ rfl; exact hdxm
            exact haux (m - 1 + 1) (by omega)
          obtain ⟨s, hs, y, hy⟩ :=
            (extComplex_exactAt_iff R K A W (m - 1)).1 (hac (m - 1)) x.1 hdxm'
          have hym : y ∈ W'sub (m - 1 - 1) := by
            have h1 : m - 1 - 1 < m - 1 := by omega
            simp [W'sub, if_pos h1]
          refine ⟨s, hs, ⟨y, hym⟩, Subtype.ext ?_⟩
          have hval : ((W'.d (m - 1 - 1) (m - 1)).hom ⟨y, hym⟩).1 =
              (W.d (m - 1 - 1) (m - 1)).hom y := by
            have haux : ∀ t : ℤ, m - 1 - 1 + 1 = t →
                ((W'.d (m - 1 - 1) t).hom ⟨y, hym⟩).1 = (W.d (m - 1 - 1) t).hom y := by
              rintro _ rfl
              have hd : W'.d (m - 1 - 1) (m - 1 - 1 + 1) = W'd (m - 1 - 1) :=
                CochainComplex.of_d W'obj W'd (m - 1 - 1)
              rw [hd]; rfl
            exact haux (m - 1) (by omega)
          rw [hval]; exact hy
        · have h1 : ¬ (n < m - 1) := by omega
          have hx0 : x = 0 := Subtype.ext (by
            simpa [W'sub, if_neg h1, dif_neg heq] using x.2)
          exact ⟨1, one_ne_zero, 0, by rw [hx0, map_zero, smul_zero]⟩
    have hW'_tors_k : isRTorsion R (BoundedLatticeDerived R A)
        ((isAcyclicLattice R A).trW.Q.obj (mkBounded W' a (a + ↑k))) :=
      ih a W' hW'ac
    have hW'_tors : isRTorsion R (BoundedLatticeDerived R A)
        ((isAcyclicLattice R A).trW.Q.obj (mkBounded W' a m)) := hW'_tors_k
    -- Build degreewise short exact sequence 0 → W' → W → C → 0
    let ιMap : W' ⟶ W :=
      { f := fun n => ObjectProperty.homMk (ModuleCat.ofHom (W'sub n).subtype)
        comm' := fun i j hij => by
          cases (show i + 1 = j from hij)
          have hd : W'.d i (i + 1) = W'd i := CochainComplex.of_d W'obj W'd i
          rw [hd]; rfl }
    let rangeHom : W.X (m - 1) ⟶ ImL := ObjectProperty.homMk (ModuleCat.ofHom
      (LinearMap.rangeRestrict (W.d (m - 1) m).hom.hom))
    let πDeg : ∀ n : ℤ, W.X n ⟶ C.X n := fun n =>
      if h1 : n = m - 1 then
        eqToHom (congrArg W.X h1) ≫ rangeHom ≫
          eqToHom (show ImL = C.X n by change ImL = Cobj n; rw [h1, hCm1])
      else if h2 : n = m then
        eqToHom (show W.X n = C.X n by change W.X n = Cobj n; rw [h2, hCm])
      else 0
    let πMap : W ⟶ C :=
      { f := πDeg
        comm' := fun i j hij => by
          have hij' : i + 1 = j := hij
          by_cases h1 : i = m - 1
          · have hj : j = m := by omega
            have hne : j ≠ m - 1 := by omega
            rw [hC_d i j h1 hj]
            simp only [πDeg, dif_pos h1, dif_neg hne, dif_pos hj, Category.assoc,
              eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            subst i; subst j
            simp only [eqToHom_refl, Category.id_comp]; rfl
          · have hCd : C.d i j = 0 := by
              cases hij'
              have hd : C.d i (i + 1) = Cd i := CochainComplex.of_d Cobj Cd i
              rw [hd]; simp [Cd, dif_neg h1]
            rw [hCd, comp_zero]
            by_cases h2 : j = m - 1
            · have hwr : W.d i (m - 1) ≫ rangeHom = 0 := by
                apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                exact Subtype.ext (appL (W.d_comp_d i (m - 1) m) x)
              have haux : ∀ t : ℤ, t = m - 1 → 0 = W.d i t ≫ πDeg t := by
                rintro _ rfl
                have hπ : πDeg (m - 1) =
                    rangeHom ≫ eqToHom (show ImL = C.X (m - 1) from hCm1.symm) := by simp [πDeg]
                rw [hπ, ← Category.assoc, hwr, zero_comp]
              exact haux _ h2
            · have hj2 : j ≠ m := by omega
              simp [πDeg, dif_neg h2, dif_neg hj2] }
    have hcomp : ιMap ≫ πMap = 0 := by
      apply HomologicalComplex.Hom.ext; funext n
      change ιMap.f n ≫ πDeg n = 0
      by_cases h1 : n = m - 1
      · subst n
        simp only [πDeg, dif_pos rfl, eqToHom_refl, Category.id_comp, ← Category.assoc]
        have hir : ιMap.f (m - 1) ≫ rangeHom = 0 := by
          apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          apply Subtype.ext
          have hlt' : ¬ (m - 1 < m - 1) := lt_irrefl _
          have hx2 : (W.d (m - 1) m).hom x.1 = 0 := by
            simpa [W'sub, if_neg hlt', castSubW, Ker] using x.2
          exact hx2
        rw [hir, zero_comp]
      · by_cases h2 : n = m
        · subst n
          have hlt : ¬ (m < m - 1) := by omega
          have hne : m ≠ m - 1 := by omega
          apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          have hx0 : x.1 = 0 := by simpa [W'sub, if_neg hlt, dif_neg hne] using x.2
          change (πDeg m).hom x.1 = 0; rw [hx0, map_zero]
        · simp [πDeg, dif_neg h1, dif_neg h2]
    have hinj : ∀ n : ℤ, Function.Injective (ιMap.f n).hom := fun _ _ _ h => Subtype.ext h
    have hsurj : ∀ n : ℤ, Function.Surjective (πMap.f n).hom := by
      intro n
      by_cases h1 : n = m - 1
      · subst n
        let eC : C.X (m - 1) ≅ ImL := eqToIso hCm1
        intro z
        obtain ⟨x, hx⟩ := (eC.hom.hom z).2
        refine ⟨x, ?_⟩
        have hinje : Function.Injective eC.hom.hom := fun a b h => by
          have h1 : eC.inv.hom (eC.hom.hom a) = eC.inv.hom (eC.hom.hom b) := congrArg eC.inv.hom h
          have ha : eC.inv.hom (eC.hom.hom a) = a := appL eC.hom_inv_id a
          have hb : eC.inv.hom (eC.hom.hom b) = b := appL eC.hom_inv_id b
          exact ha.symm.trans (h1.trans hb)
        apply hinje
        have hpe : πMap.f (m - 1) ≫ eC.hom = rangeHom := by
          simp [πMap, πDeg, eC, Category.assoc]
        change (πMap.f (m - 1) ≫ eC.hom).hom x = eC.hom.hom z
        rw [hpe]; exact Subtype.ext hx
      · by_cases h2 : n = m
        · subst n
          have hne : m ≠ m - 1 := by omega
          let eC : W.X m ≅ C.X m := eqToIso hCm.symm
          intro z
          refine ⟨eC.inv.hom z, ?_⟩
          have hp : πMap.f m = eC.hom := by simp [πMap, πDeg, dif_neg hne, eC]
          change (πMap.f m).hom (eC.inv.hom z) = z
          rw [hp]; exact appL eC.inv_hom_id z
        · intro x
          have hz : IsZero (C.X n) := by
            change IsZero (Cobj n); simp only [Cobj, if_neg h1, if_neg h2]; exact hZ0
          exact ⟨0, (map_zero _).trans (appL (hz.eq_of_src (𝟙 (C.X n)) 0) x).symm⟩
    have hex : ∀ n : ℤ, ∀ x : (W.X n).obj, (πMap.f n).hom x = 0 →
        ∃ y : (W'.X n).obj, (ιMap.f n).hom y = x := by
      intro n x hx
      by_cases hlt : n < m - 1
      · exact ⟨⟨x, by simp [W'sub, if_pos hlt]⟩, rfl⟩
      · by_cases h1 : n = m - 1
        · subst n
          let eC : C.X (m - 1) ≅ ImL := eqToIso hCm1
          have hpe : πMap.f (m - 1) ≫ eC.hom = rangeHom := by
            simp [πMap, πDeg, eC, Category.assoc]
          have hr0 : rangeHom.hom x = 0 := by
            rw [← hpe]
            change eC.hom.hom ((πMap.f (m - 1)).hom x) = 0
            rw [hx, map_zero]
          have hdx : (W.d (m - 1) m).hom x = 0 := congrArg Subtype.val hr0
          have hlt' : ¬ (m - 1 < m - 1) := lt_irrefl _
          exact ⟨⟨x, by simpa [W'sub, if_neg hlt', castSubW, Ker] using hdx⟩, rfl⟩
        · by_cases h2 : n = m
          · subst n
            have hne : m ≠ m - 1 := by omega
            let eC : W.X m ≅ C.X m := eqToIso hCm.symm
            have hp : πMap.f m = eC.hom := by simp [πMap, πDeg, dif_neg hne, eC]
            have hx0 : x = 0 := by
              have hid : eC.inv.hom (eC.hom.hom x) = x := appL eC.hom_inv_id x
              rw [← hid, ← hp]; change eC.inv.hom ((πMap.f m).hom x) = 0; rw [hx, map_zero]
            exact ⟨0, hx0.symm⟩
          · have hz : IsZero (W.X n) := W.isZero_of_isStrictlyLE m n (by omega)
            exact ⟨0, (appL (hz.eq_of_src (𝟙 (W.X n)) 0) x).symm⟩
    exact ses_mem_isRTorsion R A a m ιMap πMap hcomp hinj hsurj hex hW'_tors hC_tors

/-! ### Section 5: Scalar-extension equivalence `TorsQuot R (D^b(L_A)) ≌ D^b((K ⊗[R] A)-mod)` -/

/-- Bounded zero-morphism factorization in `DerivedCategory C`: if `X, Y` are strictly in `[a, b]`
and `DerivedCategory.Q.map g = 0`, there is a strictly bounded `X'` in `[a, b]` and a
quasi-isomorphism `s : X' ⟶ X` such that `s ≫ g` is null-homotopic. -/
lemma derived_zero_right_fac {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {X Y : CochainComplex C ℤ} (a b : ℤ)
    [X.IsStrictlyGE a] [X.IsStrictlyLE b] [Y.IsStrictlyGE a] [Y.IsStrictlyLE b]
    (g : X ⟶ Y) (hg : (DerivedCategory.Q (C := C)).map g = 0) :
    ∃ (X' : CochainComplex C ℤ) (_ : X'.IsStrictlyGE a) (_ : X'.IsStrictlyLE b)
      (s : X' ⟶ X) (_ : QuasiIso s), Nonempty (Homotopy (s ≫ g) 0) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  have hQh : DerivedCategory.Qh.map (q.map g) = 0 := by
    have hnat := DerivedCategory.quotientCompQhIso_hom_naturality g
    have hzero : DerivedCategory.Qh.map (q.map g) ≫
        (DerivedCategory.quotientCompQhIso C).hom.app Y =
        0 ≫ (DerivedCategory.quotientCompQhIso C).hom.app Y := by
      rw [hnat, hg, comp_zero, zero_comp]
    exact (cancel_mono _).1 hzero
  let rf1 : W.RightFraction (q.obj X) (q.obj Y) :=
    MorphismProperty.RightFraction.mk (𝟙 (q.obj X)) (W.id_mem _) (q.map g)
  let rf2 : W.RightFraction (q.obj X) (q.obj Y) :=
    MorphismProperty.RightFraction.mk (𝟙 (q.obj X)) (W.id_mem _) 0
  have hrel : MorphismProperty.RightFractionRel rf1 rf2 :=
    (MorphismProperty.RightFraction.map_eq_iff DerivedCategory.Qh W rf1 rf2).1
      (by simp [rf1, rf2, MorphismProperty.RightFraction.map, hQh])
  obtain ⟨Z, t, u, _, htg, ht⟩ := hrel
  dsimp [rf1, rf2] at ht htg
  simp only [Category.comp_id, comp_zero] at ht htg
  cases Z with | mk Z₀_raw =>
  let Z₀ : CochainComplex C ℤ := Z₀_raw
  obtain ⟨t₀, ht₀⟩ := q.map_surjective t
  change Z₀ ⟶ X at t₀
  rw [← ht₀] at ht htg
  have : IsIso (DerivedCategory.Qh.map (q.map t₀)) :=
    Localization.inverts DerivedCategory.Qh W (q.map t₀) ht
  have hQiso : IsIso (DerivedCategory.Q.map t₀) := by
    have hnat := DerivedCategory.quotientCompQhIso_hom_naturality t₀
    have heq : DerivedCategory.Q.map t₀ =
        ((DerivedCategory.quotientCompQhIso C).app Z₀).inv ≫
        DerivedCategory.Qh.map (q.map t₀) ≫
        ((DerivedCategory.quotientCompQhIso C).app X).hom :=
      ((Iso.eq_inv_comp ((DerivedCategory.quotientCompQhIso C).app Z₀)).2 hnat.symm)
    rw [heq]; infer_instance
  have : QuasiIso t₀ := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := t₀)).1 hQiso
  -- Truncate Z₀ to ≤ b then to ≥ a
  let Z₁ : CochainComplex C ℤ := Z₀.truncLE b
  let t₁ : Z₁ ⟶ X := Z₀.ιTruncLE b ≫ t₀
  have ht₁_eq : t₁ = CochainComplex.truncLEMap t₀ b ≫ X.ιTruncLE b :=
    (CochainComplex.ιTruncLE_naturality t₀ b).symm
  have : QuasiIso (CochainComplex.truncLEMap t₀ b) := by
    rw [CochainComplex.quasiIso_truncLEMap_iff]
    intro i hi; infer_instance
  have : QuasiIso t₁ := by rw [ht₁_eq]; infer_instance
  have H₀ : Homotopy (t₀ ≫ g) 0 :=
    HomotopyCategory.homotopyOfEq (t₀ ≫ g) 0 (by rw [q.map_zero, q.map_comp]; exact htg)
  have H₁ : Homotopy (t₁ ≫ g) 0 := by
    dsimp only [t₁]; rw [Category.assoc]
    exact (H₀.compLeft (Z₀.ιTruncLE b)).trans (Homotopy.ofEq comp_zero)
  let X' : CochainComplex C ℤ := Z₁.truncGE a
  let s : X' ⟶ X := CochainComplex.truncGEMap t₁ a ≫ inv (X.πTruncGE a)
  have : QuasiIso (CochainComplex.truncGEMap t₁ a) := by
    rw [CochainComplex.quasiIso_truncGEMap_iff]
    intro i hi; infer_instance
  have : QuasiIso s := inferInstanceAs (QuasiIso (CochainComplex.truncGEMap t₁ a ≫ _))
  have hπs : Z₁.πTruncGE a ≫ s = t₁ := by
    dsimp only [s]
    rw [← Category.assoc, CochainComplex.πTruncGE_naturality t₁ a, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hπiso : ∀ j : ℤ, a < j → IsIso ((Z₁.πTruncGE a).f j) := fun j hj => by
    let e := ComplexShape.embeddingUpIntGE a
    let k : ℕ := (j - a).toNat
    have hk : e.f k = j := show a + (k : ℤ) = j by omega
    have hnb : ¬ e.BoundaryGE k := by
      dsimp only [ComplexShape.Embedding.BoundaryGE]
      exact fun h => h.2 (k - 1) (show a + ((k - 1 : ℕ) : ℤ) + 1 = a + (k : ℤ) by omega)
    change IsIso
      ((e.liftExtend (Z₁.restrictionToTruncGE' e) (Z₁.restrictionToTruncGE'_hasLift e)).f j)
    rw [e.isIso_liftExtend_f_iff _ _ hk,
      Z₁.restrictionToTruncGE'_f_eq_iso_hom_iso_inv e rfl hnb]
    infer_instance
  let hfn : ∀ i j : ℤ, X'.X i ⟶ Y.X j := fun i j =>
    if h : a < i then
      have : IsIso ((Z₁.πTruncGE a).f i) := hπiso i h
      inv ((Z₁.πTruncGE a).f i) ≫ H₁.hom i j
    else 0
  have H₂ : Homotopy (s ≫ g) 0 :=
    { hom := hfn
      zero := fun i j hij => by
        dsimp only [hfn]; split_ifs with h
        · rw [H₁.zero i j hij, comp_zero]
        · rfl
      comm := fun n => by
        rw [HomologicalComplex.zero_f_apply, add_zero]
        have : Epi ((Z₁.πTruncGE a).f n) := inferInstanceAs
          (Epi ((HomologicalComplex.πTruncGE Z₁ (ComplexShape.embeddingUpIntGE a)).f n))
        apply (cancel_epi ((Z₁.πTruncGE a).f n)).1
        have hlhs : (Z₁.πTruncGE a).f n ≫ (s ≫ g).f n = (t₁ ≫ g).f n := by
          rw [← HomologicalComplex.comp_f, ← Category.assoc, hπs]
        have h1comm := H₁.comm n
        rw [HomologicalComplex.zero_f_apply, add_zero] at h1comm
        rw [hlhs, h1comm, Preadditive.comp_add,
          dNext_eq hfn (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
          dNext_eq H₁.hom (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
          prevD_eq hfn (show (ComplexShape.up ℤ).Rel (n - 1) n by simp),
          prevD_eq H₁.hom (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
        congr 1
        · have hπd : (Z₁.πTruncGE a).f n ≫ X'.d n (n + 1) =
              Z₁.d n (n + 1) ≫ (Z₁.πTruncGE a).f (n + 1) := (Z₁.πTruncGE a).comm n (n + 1)
          rw [← Category.assoc, hπd, Category.assoc (Z₁.d n (n + 1))]
          by_cases hna : a ≤ n
          · have hlt : a < n + 1 := by omega
            have : IsIso ((Z₁.πTruncGE a).f (n + 1)) := hπiso (n + 1) hlt
            dsimp only [hfn]; rw [dif_pos hlt, IsIso.hom_inv_id_assoc]
          · exact IsZero.eq_of_tgt (Y.isZero_of_isStrictlyGE a n (by omega)) _ _
        · by_cases hlt : a < n
          · have : IsIso ((Z₁.πTruncGE a).f n) := hπiso n hlt
            dsimp only [hfn]; rw [dif_pos hlt, ← Category.assoc, IsIso.hom_inv_id_assoc]
          · have hY : IsZero (Y.X (n - 1)) := Y.isZero_of_isStrictlyGE a (n - 1) (by omega)
            rw [IsZero.eq_of_src hY (Y.d (n - 1) n) 0, comp_zero, comp_zero, comp_zero] }
  exact ⟨X', inferInstance, inferInstance, s, inferInstance, ⟨H₂⟩⟩

omit [Module.Free R A] in
/-- Every morphism in `D((K ⊗[R] A)-mod)` between scalar extensions of lattice complexes strictly
supported in `[a, b]` is represented by a right roof of lattice chain maps strictly supported in
`[a, b]`. -/
lemma ext_hom_implies_lattice_roof
    [IsNoetherianRing (K ⊗[R] A)]
    [HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] A))]
    {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a b : ℤ)
    [W₁.IsStrictlyGE a] [W₁.IsStrictlyLE b] [W₂.IsStrictlyGE a] [W₂.IsStrictlyLE b]
    (β' : DerivedCategory.Q.obj
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W₁) ⟶
      DerivedCategory.Q.obj
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W₂)) :
    ∃ (W' : CochainComplex (LatticeCat R A) ℤ)
      (_ : W'.IsStrictlyGE a) (_ : W'.IsStrictlyLE b)
      (t₁ : W' ⟶ W₁) (g₁ : W' ⟶ W₂),
      IsIso (DerivedCategory.Q.map
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map t₁)) ∧
      DerivedCategory.Q.map
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map g₁) =
      DerivedCategory.Q.map
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map t₁) ≫ β' := by
  let Smap : CochainComplex (LatticeCat R A) ℤ ⥤
      CochainComplex (FGModuleCat.{u} (K ⊗[R] A)) ℤ :=
    (scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)
  let : Linear R (FGModuleCat.{u} (K ⊗[R] A)) :=
    { homModule := fun X Y => Module.compHom (X ⟶ Y) (algebraMap R K)
      smul_comp := fun X Y Z r f g => Linear.smul_comp X Y Z (algebraMap R K r) f g
      comp_smul := fun X Y Z f r g => Linear.comp_smul X Y Z f (algebraMap R K r) g }
  have : (Smap.obj W₁).IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ a).2 (fun i hi =>
    (scalarExtMod R K A).map_isZero (W₁.isZero_of_isStrictlyGE a i hi))
  have : (Smap.obj W₁).IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ b).2 (fun i hi =>
    (scalarExtMod R K A).map_isZero (W₁.isZero_of_isStrictlyLE b i hi))
  have : (Smap.obj W₂).IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ a).2 (fun i hi =>
    (scalarExtMod R K A).map_isZero (W₂.isZero_of_isStrictlyGE a i hi))
  obtain ⟨V, _, _, t, htIso, g, hβ'⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE a b β'
  obtain ⟨W', hW'g, hW'l, ⟨eW'⟩⟩ := exists_lattice_model R K A V a b
  let t' : Smap.obj W' ⟶ Smap.obj W₁ := eW'.hom ≫ t
  let g' : Smap.obj W' ⟶ Smap.obj W₂ := eW'.hom ≫ g
  have : IsIso (DerivedCategory.Q.map t') := by
    change IsIso (DerivedCategory.Q.map (eW'.hom ≫ t))
    rw [CategoryTheory.Functor.map_comp]; infer_instance
  obtain ⟨s₁, hs₁, t₀, ht₀⟩ := clear_denom_chainMap R K A a b t'
  obtain ⟨s₂, hs₂, g₀, hg₀⟩ := clear_denom_chainMap R K A a b g'
  let t₁ : W' ⟶ W₁ := s₂ • t₀
  let g₁ : W' ⟶ W₂ := s₁ • g₀
  have hs₁₂ : s₁ * s₂ ≠ 0 := mul_ne_zero hs₁ hs₂
  have hsK : algebraMap R K (s₁ * s₂) ≠ 0 :=
    fun h0 => hs₁₂ ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h0)
  have hSt₁ : Smap.map t₁ = algebraMap R K (s₁ * s₂) • t' := by
    apply HomologicalComplex.Hom.ext; funext n
    change (scalarExtMod R K A).map (s₂ • t₀.f n) = algebraMap R K (s₁ * s₂) • t'.f n
    have ht₀n : (scalarExtMod R K A).map (t₀.f n) = algebraMap R K s₁ • t'.f n :=
      congrArg (fun m => m.f n) ht₀
    rw [scalarExtMod_map_smul, ht₀n]
    exact (ksmul_mul_fg R K A _ _ (t'.f n)).trans (by rw [← map_mul, mul_comm])
  have hSg₁ : Smap.map g₁ = algebraMap R K (s₁ * s₂) • g' := by
    apply HomologicalComplex.Hom.ext; funext n
    change (scalarExtMod R K A).map (s₁ • g₀.f n) = algebraMap R K (s₁ * s₂) • g'.f n
    have hg₀n : (scalarExtMod R K A).map (g₀.f n) = algebraMap R K s₂ • g'.f n :=
      congrArg (fun m => m.f n) hg₀
    rw [scalarExtMod_map_smul, hg₀n]
    exact (ksmul_mul_fg R K A _ _ (g'.f n)).trans (by rw [← map_mul])
  have hQt₁ : IsIso (DerivedCategory.Q.map (Smap.map t₁)) := by
    rw [hSt₁, Functor.Linear.map_smul]
    refine ⟨(algebraMap R K (s₁ * s₂))⁻¹ • inv (DerivedCategory.Q.map t'), ?_, ?_⟩
    · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hsK, one_smul,
        IsIso.hom_inv_id]
    · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hsK, one_smul,
        IsIso.inv_hom_id]
  have hmid : DerivedCategory.Q.map (Smap.map g₁) =
      DerivedCategory.Q.map (Smap.map t₁) ≫ β' := by
    rw [hSg₁, hSt₁, Functor.Linear.map_smul, Functor.Linear.map_smul, hβ', Linear.smul_comp]
    apply congrArg (algebraMap R K (s₁ * s₂) • ·)
    dsimp only [t', g']
    rw [DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp, Category.assoc,
      IsIso.hom_inv_id_assoc]
  exact ⟨W', hW'g, hW'l, t₁, g₁, hQt₁, hmid⟩

omit [Module.Free R A] in
/-- If a chain map `fc : W₀ ⟶ W₂` between lattice complexes strictly supported in `[a, b]` becomes
zero in `D^b((K ⊗[R] A)-mod)`, there exist a lattice complex `W'` strictly supported in `[a, b]`,
a chain map `t₀ : W' ⟶ W₀` whose scalar extension is an isomorphism in `D((K ⊗[R] A)-mod)`, and a
nonzero `s₂ : R` such that `s₂ • (t₀ ≫ fc)` is null-homotopic in `K^b(L_A)`. -/
lemma ext_zero_implies_torsion_zero
    [IsNoetherianRing (K ⊗[R] A)]
    [HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] A))]
    {W₀ W₂ : CochainComplex (LatticeCat R A) ℤ} (a b : ℤ)
    [W₀.IsStrictlyGE a] [W₀.IsStrictlyLE b] [W₂.IsStrictlyGE a] [W₂.IsStrictlyLE b]
    (fc : W₀ ⟶ W₂)
    (hQfc0 : DerivedCategory.Q.map
      (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map fc) = 0) :
    ∃ (W' : CochainComplex (LatticeCat R A) ℤ)
      (_ : W'.IsStrictlyGE a) (_ : W'.IsStrictlyLE b)
      (t₀ : W' ⟶ W₀) (s₂ : R),
      s₂ ≠ 0 ∧
      IsIso (DerivedCategory.Q.map
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map t₀)) ∧
      mkBoundedMap a b a b (s₂ • (t₀ ≫ fc)) = 0 := by
  let Smap : CochainComplex (LatticeCat R A) ℤ ⥤
      CochainComplex (FGModuleCat.{u} (K ⊗[R] A)) ℤ :=
    (scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)
  let q := HomotopyCategory.quotient (LatticeCat R A) (ComplexShape.up ℤ)
  have : (Smap.obj W₀).IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ a).2 (fun i hi =>
    (scalarExtMod R K A).map_isZero (W₀.isZero_of_isStrictlyGE a i hi))
  have : (Smap.obj W₀).IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ b).2 (fun i hi =>
    (scalarExtMod R K A).map_isZero (W₀.isZero_of_isStrictlyLE b i hi))
  have : (Smap.obj W₂).IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ a).2 (fun i hi =>
    (scalarExtMod R K A).map_isZero (W₂.isZero_of_isStrictlyGE a i hi))
  have : (Smap.obj W₂).IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ b).2 (fun i hi =>
    (scalarExtMod R K A).map_isZero (W₂.isZero_of_isStrictlyLE b i hi))
  obtain ⟨V, hVg, hVl, t, htqis, ⟨Htg⟩⟩ := derived_zero_right_fac a b (Smap.map fc) hQfc0
  obtain ⟨W', hW'g, hW'l, ⟨eW'⟩⟩ := exists_lattice_model R K A V a b
  let t' : Smap.obj W' ⟶ Smap.obj W₀ := eW'.hom ≫ t
  have : QuasiIso t' := inferInstanceAs (QuasiIso (eW'.hom ≫ t))
  obtain ⟨s₁, hs₁, t₀, ht₀⟩ := clear_denom_chainMap R K A a b t'
  have hs₁K : algebraMap R K s₁ ≠ 0 :=
    fun h0 => hs₁ ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h0)
  have hH' : Homotopy (Smap.map (t₀ ≫ fc)) 0 := by
    have heq : Smap.map (t₀ ≫ fc) = (algebraMap R K s₁ • eW'.hom) ≫ (t ≫ Smap.map fc) := by
      rw [Smap.map_comp, ht₀]
      exact (congrArg (· ≫ Smap.map fc)
        (Linear.smul_comp _ _ _ (algebraMap R K s₁) eW'.hom t).symm).trans
        (Category.assoc _ _ _)
    rw [heq]
    exact (Htg.compLeft (algebraMap R K s₁ • eW'.hom)).trans (Homotopy.ofEq comp_zero)
  obtain ⟨s₂, hs₂, ⟨H₀⟩⟩ := clear_denom_homotopy R K A a b hH'
  have hhom0 : mkBoundedMap a b a b (s₂ • (t₀ ≫ fc)) = 0 := by
    apply ObjectProperty.hom_ext
    change q.map (s₂ • (t₀ ≫ fc)) = q.map 0
    exact HomotopyCategory.eq_of_homotopy _ _ H₀
  have hQt₀ : IsIso (DerivedCategory.Q.map (Smap.map t₀)) := by
    rw [ht₀, Functor.Linear.map_smul]
    have : IsIso (DerivedCategory.Q.map t') := inferInstance
    refine ⟨(algebraMap R K s₁)⁻¹ • inv (DerivedCategory.Q.map t'), ?_, ?_⟩
    · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hs₁K, one_smul,
        IsIso.hom_inv_id]
    · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hs₁K, one_smul,
        IsIso.inv_hom_id]
  exact ⟨W', hW'g, hW'l, t₀, s₂, hs₂, hQt₀, hhom0⟩

omit [Module.Free R A] in
/-- Given the descended functor `Ψ` on the `R`-torsion quotient of `D^b(L_A)` and its natural
identification with `Q ∘ (K ⊗_R -)` on strictly bounded lattice complexes, `Ψ` is an equivalence
of categories. -/
lemma scalarExt_psi_isEquivalence
    [IsNoetherianRing (K ⊗[R] A)]
    [HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] A))]
    (Ψ : TorsQuot R (BoundedLatticeDerived R A) ⥤
      DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] A)))
    [Ψ.Additive]
    (mkIso : ∀ (W : CochainComplex (LatticeCat R A) ℤ) (a b : ℤ)
      [W.IsStrictlyGE a] [W.IsStrictlyLE b],
      DerivedCategory.Bounded.ι.obj
        (Ψ.obj ((isRTorsion R (BoundedLatticeDerived R A)).trW.Q.obj
          ((isAcyclicLattice R A).trW.Q.obj (mkBounded W a b)))) ≅
      DerivedCategory.Q.obj
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W))
    (mkIso_nat : ∀ {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a₁ b₁ a₂ b₂ : ℤ)
      [W₁.IsStrictlyGE a₁] [W₁.IsStrictlyLE b₁] [W₂.IsStrictlyGE a₂] [W₂.IsStrictlyLE b₂]
      (f : W₁ ⟶ W₂),
      DerivedCategory.Bounded.ι.map
        (Ψ.map ((isRTorsion R (BoundedLatticeDerived R A)).trW.Q.map
          ((isAcyclicLattice R A).trW.Q.map (mkBoundedMap a₁ b₁ a₂ b₂ f)))) =
        (mkIso W₁ a₁ b₁).hom ≫
          DerivedCategory.Q.map
            (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
          (mkIso W₂ a₂ b₂).inv)
    (qis_mem_Wtor : ∀ {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a b : ℤ)
      [W₁.IsStrictlyGE a] [W₁.IsStrictlyLE b] [W₂.IsStrictlyGE a] [W₂.IsStrictlyLE b]
      (t : W₁ ⟶ W₂),
      IsIso (DerivedCategory.Q.map
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map t)) →
      (isRTorsion R (BoundedLatticeDerived R A)).trW
        ((isAcyclicLattice R A).trW.Q.map (mkBoundedMap a b a b t))) :
    Ψ.EssSurj ∧ Ψ.Full := by
  let Wac := (isAcyclicLattice R A).trW
  let Qlat := Wac.Q
  let Wtor := (isRTorsion R (BoundedLatticeDerived R A)).trW
  let Qtor := Wtor.Q
  let mkObj (W : CochainComplex (LatticeCat R A) ℤ) (a b : ℤ)
      [W.IsStrictlyGE a] [W.IsStrictlyLE b] : TorsQuot R (BoundedLatticeDerived R A) :=
    Qtor.obj (Qlat.obj (mkBounded W a b))
  let Smap : CochainComplex (LatticeCat R A) ℤ ⥤
      CochainComplex (FGModuleCat.{u} (K ⊗[R] A)) ℤ :=
    (scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)
  -- Essential surjectivity
  have : Ψ.EssSurj := ⟨fun Y => by
    obtain ⟨⟨a, _⟩, ⟨b₀, _⟩⟩ := Y.property
    let b : ℤ := max a b₀
    have : DerivedCategory.TStructure.t.IsLE Y.obj b :=
      DerivedCategory.TStructure.t.isLE_of_le Y.obj b₀ b (le_max_right a b₀)
    obtain ⟨V, hVge, hVle, ⟨eV⟩⟩ :=
      DerivedCategory.exists_iso_Q_obj_of_isGE_of_isLE Y.obj a b
    have := hVge; have := hVle
    obtain ⟨W, hWge, hWle, ⟨eW⟩⟩ := exists_lattice_model R K A V a b
    have := hWge; have := hWle
    exact ⟨mkObj W a b, ⟨DerivedCategory.Bounded.ι.preimageIso
      (mkIso W a b ≪≫ DerivedCategory.Q.mapIso eW ≪≫ eV.symm)⟩⟩⟩
  -- Fullness
  have : Ψ.Full := ⟨fun {X Y} β => by
    let X₁ := Qtor.objPreimage X
    let eX₁ := Qtor.objObjPreimageIso X
    let X₀ := Qlat.objPreimage X₁
    let eX₀ := Qlat.objObjPreimageIso X₁
    obtain ⟨W₁, a₁, b₁, _, _, ⟨eW₁⟩⟩ := exists_strictlyBounded_iso R A X₀
    let Y₁ := Qtor.objPreimage Y
    let eY₁ := Qtor.objObjPreimageIso Y
    let Y₀ := Qlat.objPreimage Y₁
    let eY₀ := Qlat.objObjPreimageIso Y₁
    obtain ⟨W₂, a₂, b₂, _, _, ⟨eW₂⟩⟩ := exists_strictlyBounded_iso R A Y₀
    let a : ℤ := min a₁ a₂
    let b : ℤ := max (max b₁ b₂) a
    have : W₁.IsStrictlyGE a := W₁.isStrictlyGE_of_ge a a₁ (min_le_left _ _)
    have : W₁.IsStrictlyLE b := W₁.isStrictlyLE_of_le b₁ b (by omega)
    have : W₂.IsStrictlyGE a := W₂.isStrictlyGE_of_ge a a₂ (min_le_right _ _)
    have : W₂.IsStrictlyLE b := W₂.isStrictlyLE_of_le b₂ b (by omega)
    let eX : mkObj W₁ a b ≅ X := Qtor.mapIso (eW₁ ≪≫ eX₀) ≪≫ eX₁
    let eY : mkObj W₂ a b ≅ Y := Qtor.mapIso (eW₂ ≪≫ eY₀) ≪≫ eY₁
    let β' : DerivedCategory.Q.obj (Smap.obj W₁) ⟶ DerivedCategory.Q.obj (Smap.obj W₂) :=
      (mkIso W₁ a b).inv ≫
        DerivedCategory.Bounded.ι.map ((Ψ.mapIso eX).hom ≫ β ≫ (Ψ.mapIso eY).inv) ≫
        (mkIso W₂ a b).hom
    obtain ⟨W', _, _, t₁, g₁, hQt₁, hmid⟩ := ext_hom_implies_lattice_roof R K A a b β'
    have : IsIso (Qtor.map (Qlat.map (mkBoundedMap a b a b t₁))) :=
      Localization.inverts Qtor Wtor _ (qis_mem_Wtor a b t₁ hQt₁)
    let γ₀ : mkObj W₁ a b ⟶ mkObj W₂ a b :=
      inv (Qtor.map (Qlat.map (mkBoundedMap a b a b t₁))) ≫
        Qtor.map (Qlat.map (mkBoundedMap a b a b g₁))
    refine ⟨eX.inv ≫ γ₀ ≫ eY.hom, ?_⟩
    have hγ₀ : DerivedCategory.Bounded.ι.map (Ψ.map γ₀) =
        (mkIso W₁ a b).hom ≫ β' ≫ (mkIso W₂ a b).inv := by
      have hcancel : DerivedCategory.Bounded.ι.map
          (Ψ.map (Qtor.map (Qlat.map (mkBoundedMap a b a b t₁)))) ≫
          DerivedCategory.Bounded.ι.map (Ψ.map γ₀) =
          DerivedCategory.Bounded.ι.map
            (Ψ.map (Qtor.map (Qlat.map (mkBoundedMap a b a b t₁)))) ≫
          ((mkIso W₁ a b).hom ≫ β' ≫ (mkIso W₂ a b).inv) := by
        have hlhs : DerivedCategory.Bounded.ι.map
            (Ψ.map (Qtor.map (Qlat.map (mkBoundedMap a b a b t₁)))) ≫
            DerivedCategory.Bounded.ι.map (Ψ.map γ₀) =
            DerivedCategory.Bounded.ι.map
              (Ψ.map (Qtor.map (Qlat.map (mkBoundedMap a b a b g₁)))) := by
          rw [← DerivedCategory.Bounded.ι.map_comp, ← Ψ.map_comp]
          dsimp only [γ₀]
          rw [IsIso.hom_inv_id_assoc]
        rw [hlhs, mkIso_nat a b a b g₁, mkIso_nat a b a b t₁, hmid]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact (cancel_epi (DerivedCategory.Bounded.ι.map
        (Ψ.map (Qtor.map (Qlat.map (mkBoundedMap a b a b t₁)))))).1 hcancel
    have h1 : DerivedCategory.Bounded.ι.map (Ψ.map γ₀) =
        DerivedCategory.Bounded.ι.map (Ψ.map eX.hom ≫ β ≫ Ψ.map eY.inv) := by
      rw [hγ₀]; dsimp only [β', Functor.mapIso_hom, Functor.mapIso_inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    have h2 : Ψ.map γ₀ = Ψ.map eX.hom ≫ β ≫ Ψ.map eY.inv :=
      DerivedCategory.Bounded.ι.map_injective h1
    rw [Ψ.map_comp, Ψ.map_comp, h2]
    simp only [Category.assoc, ← Ψ.map_comp, eY.inv_hom_id, Ψ.map_id, Category.comp_id]
    rw [← Category.assoc, ← Ψ.map_comp, eX.inv_hom_id, Ψ.map_id, Category.id_comp]⟩
  exact ⟨inferInstance, inferInstance⟩

omit [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A] in
/-- Cancel an `R`-torsion factor and an isomorphism on the left in `TorsQuot R D`. -/
lemma torsQuot_eq_zero_of_comp_smul_eq_zero
    {W X Y : TorsQuot R (BoundedLatticeDerived R A)}
    (tf : W ⟶ X) [IsIso tf] (ff : X ⟶ Y) {s : R} (hs : s ≠ 0)
    (h : s • (tf ≫ ff) = 0) : ff = 0 := by
  have hs0 : s • ff = 0 :=
    (cancel_epi tf).1 ((Linear.comp_smul W X Y tf s ff).trans (h.trans comp_zero.symm))
  have : IsIso (s • 𝟙 X) := isIso_smul_id_torsQuot X hs
  exact (cancel_epi (s • 𝟙 X)).1
    (((Linear.smul_comp X X Y s (𝟙 X) ff).trans
      ((congrArg (s • ·) (Category.id_comp ff)).trans hs0)).trans
      comp_zero.symm)

omit [Module.Free R A] in
lemma scalarExt_psi_faithful
    [IsNoetherianRing (K ⊗[R] A)]
    [HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] A))]
    (Ψ : TorsQuot R (BoundedLatticeDerived R A) ⥤
      DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] A)))
    [Ψ.Additive]
    (mkIso : ∀ (W : CochainComplex (LatticeCat R A) ℤ) (a b : ℤ)
      [W.IsStrictlyGE a] [W.IsStrictlyLE b],
      DerivedCategory.Bounded.ι.obj
        (Ψ.obj ((isRTorsion R (BoundedLatticeDerived R A)).trW.Q.obj
          ((isAcyclicLattice R A).trW.Q.obj (mkBounded W a b)))) ≅
      DerivedCategory.Q.obj
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj W))
    (mkIso_nat : ∀ {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a₁ b₁ a₂ b₂ : ℤ)
      [W₁.IsStrictlyGE a₁] [W₁.IsStrictlyLE b₁] [W₂.IsStrictlyGE a₂] [W₂.IsStrictlyLE b₂]
      (f : W₁ ⟶ W₂),
      DerivedCategory.Bounded.ι.map
        (Ψ.map ((isRTorsion R (BoundedLatticeDerived R A)).trW.Q.map
          ((isAcyclicLattice R A).trW.Q.map (mkBoundedMap a₁ b₁ a₂ b₂ f)))) =
        (mkIso W₁ a₁ b₁).hom ≫
          DerivedCategory.Q.map
            (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
          (mkIso W₂ a₂ b₂).inv)
    (qis_mem_Wtor : ∀ {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a b : ℤ)
      [W₁.IsStrictlyGE a] [W₁.IsStrictlyLE b] [W₂.IsStrictlyGE a] [W₂.IsStrictlyLE b]
      (t : W₁ ⟶ W₂),
      IsIso (DerivedCategory.Q.map
        (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).map t)) →
      (isRTorsion R (BoundedLatticeDerived R A)).trW
        ((isAcyclicLattice R A).trW.Q.map (mkBoundedMap a b a b t))) :
    Ψ.Faithful := by
  let Wac := (isAcyclicLattice R A).trW
  let Qlat := Wac.Q
  let Wtor := (isRTorsion R (BoundedLatticeDerived R A)).trW
  let Qtor := Wtor.Q
  let mkObj (W : CochainComplex (LatticeCat R A) ℤ) (a b : ℤ)
      [W.IsStrictlyGE a] [W.IsStrictlyLE b] : TorsQuot R (BoundedLatticeDerived R A) :=
    Qtor.obj (Qlat.obj (mkBounded W a b))
  let Smap : CochainComplex (LatticeCat R A) ℤ ⥤
      CochainComplex (FGModuleCat.{u} (K ⊗[R] A)) ℤ :=
    (scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)
  have : Qtor.Additive := Localization.functor_additive Qtor Wtor
  exact Functor.faithful_of_comp_cancel_zero_of_hasLeftCalculusOfFractions Qtor Wtor Ψ
      (fun X₁ Y₁ f₁ hf₁ => by
        let X₀ := Qlat.objPreimage X₁
        let eX₀ := Qlat.objObjPreimageIso X₁
        let Y₀ := Qlat.objPreimage Y₁
        let eY₀ := Qlat.objObjPreimageIso Y₁
        obtain ⟨W₁, a₁, b₁, _, _, ⟨eW₁⟩⟩ := exists_strictlyBounded_iso R A X₀
        obtain ⟨W₂, a₂, b₂, _, _, ⟨eW₂⟩⟩ := exists_strictlyBounded_iso R A Y₀
        let eX : Qlat.obj (mkBounded W₁ a₁ b₁) ≅ X₁ := eW₁ ≪≫ eX₀
        let eY : Qlat.obj (mkBounded W₂ a₂ b₂) ≅ Y₁ := eW₂ ≪≫ eY₀
        let f₁' : Qlat.obj (mkBounded W₁ a₁ b₁) ⟶ Qlat.obj (mkBounded W₂ a₂ b₂) :=
          eX.hom ≫ f₁ ≫ eY.inv
        obtain ⟨rf, hrf⟩ := Localization.exists_rightFraction Qlat Wac f₁'
        have : IsIso (Qlat.map rf.s) := Localization.inverts Qlat Wac rf.s rf.hs
        suffices hrf0 : Qtor.map (Qlat.map rf.f) = 0 by
          have hf₁'0 : Qtor.map f₁' = 0 := by
            rw [hrf, MorphismProperty.RightFraction.map, CategoryTheory.Functor.map_comp, hrf0,
              comp_zero]
          have : f₁ = eX.inv ≫ f₁' ≫ eY.hom := by simp [f₁']
          rw [this, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hf₁'0,
            zero_comp, comp_zero]
        have hψrf : Ψ.map (Qtor.map (Qlat.map rf.f)) = 0 := by
          have h1 : f₁' = inv (Qlat.map rf.s) ≫ Qlat.map rf.f := hrf
          have h2 : Qlat.map rf.f = Qlat.map rf.s ≫ eX.hom ≫ f₁ ≫ eY.inv := by simp [f₁', h1]
          rw [h2]; simp only [CategoryTheory.Functor.map_comp, hf₁, zero_comp, comp_zero]
        let q := HomotopyCategory.quotient (LatticeCat R A) (ComplexShape.up ℤ)
        obtain ⟨W₀, c₁, c₂', _, _, u₀, hu₀⟩ := exists_strictlyBounded_trW R A rf.X'
        have : IsIso (Qlat.map u₀) := Localization.inverts Qlat Wac u₀ hu₀
        let a : ℤ := min c₁ a₂
        let b : ℤ := max (max c₂' b₂) a
        have : W₀.IsStrictlyGE a := W₀.isStrictlyGE_of_ge a c₁ (min_le_left _ _)
        have : W₀.IsStrictlyLE b := W₀.isStrictlyLE_of_le c₂' b (by omega)
        have : W₂.IsStrictlyGE a := W₂.isStrictlyGE_of_ge a a₂ (min_le_right _ _)
        have : W₂.IsStrictlyLE b := W₂.isStrictlyLE_of_le b₂ b (by omega)
        obtain ⟨fc, hfc⟩ := q.map_surjective (u₀ ≫ rf.f).hom
        have hfc_eq : mkBoundedMap c₁ c₂' a₂ b₂ fc = u₀ ≫ rf.f := ObjectProperty.hom_ext _ hfc
        suffices hfc0 : Qtor.map (Qlat.map (mkBoundedMap a b a b fc)) = 0 by
          have hfc0' : Qtor.map (Qlat.map (u₀ ≫ rf.f)) = 0 := by rwa [← hfc_eq]
          rw [Qlat.map_comp, Qtor.map_comp] at hfc0'
          exact (cancel_epi (Qtor.map (Qlat.map u₀))).1 (by rw [hfc0', comp_zero])
        have hQfc0 : DerivedCategory.Q.map (Smap.map fc) = 0 := by
          have hψfc : Ψ.map (Qtor.map (Qlat.map (mkBoundedMap a b a b fc))) = 0 := by
            change Ψ.map (Qtor.map (Qlat.map (mkBoundedMap c₁ c₂' a₂ b₂ fc))) = 0
            rw [hfc_eq, Qlat.map_comp, Qtor.map_comp, Ψ.map_comp, hψrf, comp_zero]
          have hnat := (mkIso_nat a b a b fc).symm
          rw [hψfc, DerivedCategory.Bounded.ι.map_zero] at hnat
          have h1 : (mkIso W₀ a b).hom ≫ DerivedCategory.Q.map (Smap.map fc) = 0 := by
            rw [← cancel_mono (mkIso W₂ a b).inv, Category.assoc, hnat, zero_comp]
          exact (cancel_epi (mkIso W₀ a b).hom).1 (by rw [h1, comp_zero])
        obtain ⟨W', _, _, t₀, s₂, hs₂, hQt₀, hhom0⟩ :=
          ext_zero_implies_torsion_zero R K A a b fc hQfc0
        let mt : mkBounded W' a b ⟶ mkBounded W₀ a b := mkBoundedMap a b a b t₀
        let mf : mkBounded W₀ a b ⟶ mkBounded W₂ a b := mkBoundedMap a b a b fc
        have hsm : s₂ • (mt ≫ mf) = 0 := by
          have : s₂ • (mt ≫ mf) = mkBoundedMap a b a b (s₂ • (t₀ ≫ fc)) :=
            ObjectProperty.hom_ext _ (by
              change s₂ • (q.map t₀ ≫ q.map fc) = q.map (s₂ • (t₀ ≫ fc))
              rw [← q.map_comp, Functor.Linear.map_smul])
          exact this.trans hhom0
        let tf := Qtor.map (Qlat.map mt)
        let ff := Qtor.map (Qlat.map mf)
        have : IsIso tf := Localization.inverts Qtor Wtor _ (qis_mem_Wtor a b t₀ hQt₀)
        have hprod0 : s₂ • (tf ≫ ff) = 0 := by
          dsimp only [tf, ff]
          rw [← Qtor.map_comp, ← Qlat.map_comp,
            ← Functor.Linear.map_smul, ← Functor.Linear.map_smul,
            hsm, Qlat.map_zero, Qtor.map_zero]
        exact torsQuot_eq_zero_of_comp_smul_eq_zero R A tf ff hs₂ hprod0)

omit [Module.Free R A] in
lemma scalarExt_derivedEquiv
    [IsNoetherianRing (K ⊗[R] A)]
    [HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] A))] :
    (letI : Linear K (TorsQuot R (BoundedLatticeDerived R A)) :=
       linearOfInvertible R K (fun Y _ hr => isIso_smul_id_torsQuot Y hr)
     NonemptyLinearTriangulatedEquiv K
       (TorsQuot R (BoundedLatticeDerived R A))
       (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] A)))) := by
  let linKT : Linear K (TorsQuot R (BoundedLatticeDerived R A)) :=
    linearOfInvertible R K (fun Y _ hr => isIso_smul_id_torsQuot Y hr)
  let Cfg := FGModuleCat.{u} (K ⊗[R] A)
  let Db := DerivedCategory.Bounded Cfg
  -- Ensure compatible R-linear structure on Cfg, DerivedCategory Cfg, and Db
  let : Linear R Cfg :=
    { homModule := fun X Y => Module.compHom (X ⟶ Y) (algebraMap R K)
      smul_comp := fun _ _ _ r f g => Linear.smul_comp _ _ _ (algebraMap R K r) f g
      comp_smul := fun _ _ _ f r g => Linear.comp_smul _ _ _ f (algebraMap R K r) g }
  have : (scalarExtMod R K A).Linear R :=
    { map_smul := fun f r => scalarExtMod_map_smul R K A r f }
  -- Build F₀ : BoundedLatticeHomotopy R A ⥤ DerivedCategory Cfg
  let Fraw : BoundedLatticeHomotopy R A ⥤ DerivedCategory Cfg :=
    (homotopyBounded (LatticeCat R A)).ι ⋙
      (scalarExtMod R K A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh
  have hFbdd : ∀ X : BoundedLatticeHomotopy R A,
      DerivedCategory.TStructure.t.bounded (Fraw.obj X) := by
    intro X
    obtain ⟨hplus, ⟨Y, b, hb, ⟨eY⟩⟩⟩ := X.property
    obtain ⟨a, ha⟩ := (HomotopyCategory.plus_quotient_obj_iff X.obj.as).1 hplus
    have := ha; have := hb
    let S := scalarExtMod R K A
    let SX : CochainComplex Cfg ℤ := (S.mapHomologicalComplex (ComplexShape.up ℤ)).obj X.obj.as
    let SY : CochainComplex Cfg ℤ := (S.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y
    have : SX.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff SX a).2 (fun i hi =>
      S.map_isZero (CochainComplex.isZero_of_isStrictlyGE X.obj.as a i hi))
    have : SY.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff SY b).2 (fun i hi =>
      S.map_isZero (Y.isZero_of_isStrictlyLE b i hi))
    have eSX : Fraw.obj X ≅ DerivedCategory.Q.obj SX :=
      (DerivedCategory.quotientCompQhIso Cfg).app SX
    have eSY : Fraw.obj X ≅ DerivedCategory.Q.obj SY :=
      DerivedCategory.Qh.mapIso ((S.mapHomotopyCategory (ComplexShape.up ℤ)).mapIso eY) ≪≫
        (DerivedCategory.quotientCompQhIso Cfg).app SY
    refine ⟨⟨a, DerivedCategory.TStructure.t.isGE_of_iso eSX.symm a⟩,
      ⟨b, DerivedCategory.TStructure.t.isLE_of_iso eSY.symm b⟩⟩
  let F₀ : BoundedLatticeHomotopy R A ⥤ Db :=
    DerivedCategory.TStructure.t.bounded.lift Fraw hFbdd
  have : ∀ n : ℤ, (shiftFunctor Db n).Additive :=
    shift_additive_fullSubcategory DerivedCategory.TStructure.t.bounded
  let linRDb : Linear R Db :=
    { homModule := fun X Y => Module.compHom (X ⟶ Y) (algebraMap R K)
      smul_comp := fun _ _ _ r f g => Linear.smul_comp _ _ _ (algebraMap R K r) f g
      comp_smul := fun _ _ _ f r g => Linear.comp_smul _ _ _ f (algebraMap R K r) g }
  have : F₀.Linear R :=
    { map_smul := fun f r => ObjectProperty.hom_ext _
        (Functor.Linear.map_smul (R := R) (F := Fraw) f r) }
  -- Step 1: F₀ inverts (isAcyclicLattice R A).trW
  let Wac := (isAcyclicLattice R A).trW
  let Qlat := Wac.Q
  have : Qlat.mapArrow.EssSurj := Localization.essSurj_mapArrow Qlat Wac
  have hF₀_inv : Wac.IsInvertedBy F₀ := by
    rintro X Y f ⟨Z, g, h, hT, hZ⟩
    have hZ0 : IsZero (F₀.obj Z) := by
      rw [IsZero.iff_id_eq_zero]
      apply ObjectProperty.hom_ext
      change 𝟙 (Fraw.obj Z) = 0
      rw [← IsZero.iff_id_eq_zero]
      have hZex : ∀ n : ℤ,
          (((isLattice R A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z.obj.as).ExactAt n :=
        (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt _).1 hZ
      have hSZex : ∀ n : ℤ,
          (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z.obj.as).ExactAt n :=
        fun n => extComplex_exactAt_of_modComplex R K A (hZex n)
      have hmem : HomotopyCategory.subcategoryAcyclic Cfg
          ((HomotopyCategory.quotient Cfg (ComplexShape.up ℤ)).obj
            (((scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z.obj.as)) :=
        (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt _).2 hSZex
      have h0trW : (HomotopyCategory.subcategoryAcyclic Cfg).trW
          (0 : (0 : HomotopyCategory Cfg (ComplexShape.up ℤ)) ⟶
            ((scalarExtMod R K A).mapHomotopyCategory (ComplexShape.up ℤ)).obj Z.obj) :=
        zero_to_mem_trW (HomotopyCategory.subcategoryAcyclic Cfg) hmem
      rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h0trW
      have : IsIso (DerivedCategory.Qh.map
          (0 : (0 : HomotopyCategory Cfg (ComplexShape.up ℤ)) ⟶
            ((scalarExtMod R K A).mapHomotopyCategory (ComplexShape.up ℤ)).obj Z.obj)) :=
        Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso Cfg _) _ h0trW
      exact IsZero.of_iso (Functor.map_isZero _ (isZero_zero _))
        (asIso (DerivedCategory.Qh.map
          (0 : (0 : HomotopyCategory Cfg (ComplexShape.up ℤ)) ⟶
            ((scalarExtMod R K A).mapHomotopyCategory (ComplexShape.up ℤ)).obj Z.obj))).symm
    exact (Triangle.isZero₃_iff_isIso₁ _ (F₀.map_distinguished _ hT)).1 hZ0
  obtain ⟨F₁, hLF₁, hcsF₁, htrF₁⟩ := lift_isTriangulated Qlat Wac F₀ hF₀_inv
  have : F₁.Linear R := (Localization.functor_linear_iff Qlat Wac R F₀ F₁).1 inferInstance
  -- Step 2: F₁ inverts (isRTorsion R (BoundedLatticeDerived R A)).trW
  let Wtor := (isRTorsion R (BoundedLatticeDerived R A)).trW
  let Qtor := Wtor.Q
  have : Qtor.mapArrow.EssSurj := Localization.essSurj_mapArrow Qtor Wtor
  have hF₁_inv : Wtor.IsInvertedBy F₁ := by
    rintro X Y f ⟨Z, g, h, hT, r, hr, hZ⟩
    have hrK : algebraMap R K r ≠ 0 :=
      fun h0 => hr ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R K) _ h0)
    have hZ0 : IsZero (F₁.obj Z) := by
      rw [IsZero.iff_id_eq_zero]
      have hsm : (algebraMap R K r) • 𝟙 (F₁.obj Z) = 0 := by
        change r • 𝟙 (F₁.obj Z) = 0
        rw [← CategoryTheory.Functor.map_id, ← Functor.Linear.map_smul, hZ,
          CategoryTheory.Functor.map_zero]
      calc 𝟙 (F₁.obj Z) = (algebraMap R K r)⁻¹ • ((algebraMap R K r) • 𝟙 (F₁.obj Z)) := by
            rw [smul_smul, inv_mul_cancel₀ hrK, one_smul]
        _ = 0 := by rw [hsm, smul_zero]
    exact (Triangle.isZero₃_iff_isIso₁ _ (F₁.map_distinguished _ hT)).1 hZ0
  obtain ⟨Ψ, hLΨ, hcsΨ, htrΨ⟩ := lift_isTriangulated Qtor Wtor F₁ hF₁_inv
  have : Ψ.Linear R := (Localization.functor_linear_iff Qtor Wtor R F₁ Ψ).1 inferInstance
  have : Ψ.Linear K := functor_linearK_of_linearR R K
    (fun r f => linearOfInvertible_algebraMap R K _ r f)
    (fun _ _ => rfl) Ψ
  -- Helper iso: DerivedCategory.Bounded.ι.obj (Ψ.obj (Qtor.obj (Qlat.obj (mkBounded W a b))))
  --   ≅ DerivedCategory.Q.obj ((scalarExtMod.mapHomologicalComplex _).obj W)
  let eΨF₀ : Qlat ⋙ Qtor ⋙ Ψ ≅ F₀ :=
    Functor.isoWhiskerLeft Qlat (Localization.Lifting.iso Qtor Wtor F₁ Ψ) ≪≫
      Localization.Lifting.iso Qlat Wac F₀ F₁
  let mkObj : ∀ (W : CochainComplex (LatticeCat R A) ℤ) (a b : ℤ)
      [W.IsStrictlyGE a] [W.IsStrictlyLE b], TorsQuot R (BoundedLatticeDerived R A) :=
    fun W a b _ _ => Qtor.obj (Qlat.obj (mkBounded W a b))
  let Smap : CochainComplex (LatticeCat R A) ℤ ⥤ CochainComplex Cfg ℤ :=
    (scalarExtMod R K A).mapHomologicalComplex (ComplexShape.up ℤ)
  let mkIso : ∀ (W : CochainComplex (LatticeCat R A) ℤ) (a b : ℤ)
      [W.IsStrictlyGE a] [W.IsStrictlyLE b],
      DerivedCategory.Bounded.ι.obj (Ψ.obj (mkObj W a b)) ≅
        DerivedCategory.Q.obj (Smap.obj W) :=
    fun W a b _ _ =>
      DerivedCategory.Bounded.ι.mapIso (eΨF₀.app (mkBounded W a b)) ≪≫
        (DerivedCategory.quotientCompQhIso Cfg).app (Smap.obj W)
  have mkIso_nat : ∀ {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a₁ b₁ a₂ b₂ : ℤ)
      [W₁.IsStrictlyGE a₁] [W₁.IsStrictlyLE b₁] [W₂.IsStrictlyGE a₂] [W₂.IsStrictlyLE b₂]
      (f : W₁ ⟶ W₂),
      DerivedCategory.Bounded.ι.map (Ψ.map (Qtor.map (Qlat.map (mkBoundedMap a₁ b₁ a₂ b₂ f)))) =
        (mkIso W₁ a₁ b₁).hom ≫ DerivedCategory.Q.map (Smap.map f) ≫ (mkIso W₂ a₂ b₂).inv := by
    intro W₁ W₂ a₁ b₁ a₂ b₂ _ _ _ _ f
    let m := mkBoundedMap a₁ b₁ a₂ b₂ f
    have h1 : DerivedCategory.Bounded.ι.map (Ψ.map (Qtor.map (Qlat.map m))) ≫
        DerivedCategory.Bounded.ι.map (eΨF₀.hom.app (mkBounded W₂ a₂ b₂)) =
        DerivedCategory.Bounded.ι.map (eΨF₀.hom.app (mkBounded W₁ a₁ b₁)) ≫
        DerivedCategory.Bounded.ι.map (F₀.map m) := by
      rw [← DerivedCategory.Bounded.ι.map_comp, ← DerivedCategory.Bounded.ι.map_comp]
      exact DerivedCategory.Bounded.ι.congr_map (eΨF₀.hom.naturality m)
    have h2 : DerivedCategory.Bounded.ι.map (F₀.map m) ≫
        (DerivedCategory.quotientCompQhIso Cfg).hom.app (Smap.obj W₂) =
        (DerivedCategory.quotientCompQhIso Cfg).hom.app (Smap.obj W₁) ≫
        DerivedCategory.Q.map (Smap.map f) :=
      DerivedCategory.quotientCompQhIso_hom_naturality (Smap.map f)
    apply (cancel_mono (mkIso W₂ a₂ b₂).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.assoc
      (DerivedCategory.Bounded.ι.map (Ψ.map (Qtor.map (Qlat.map m))))
      (DerivedCategory.Bounded.ι.map (eΨF₀.hom.app (mkBounded W₂ a₂ b₂)))
      ((DerivedCategory.quotientCompQhIso Cfg).hom.app (Smap.obj W₂))).symm.trans
      ((congrArg (· ≫ (DerivedCategory.quotientCompQhIso Cfg).hom.app (Smap.obj W₂)) h1).trans
        ((Category.assoc
          (DerivedCategory.Bounded.ι.map (eΨF₀.hom.app (mkBounded W₁ a₁ b₁)))
          (DerivedCategory.Bounded.ι.map (F₀.map m))
          ((DerivedCategory.quotientCompQhIso Cfg).hom.app (Smap.obj W₂))).trans
          ((congrArg (DerivedCategory.Bounded.ι.map (eΨF₀.hom.app (mkBounded W₁ a₁ b₁)) ≫ ·) h2).trans
            (Category.assoc
              (DerivedCategory.Bounded.ι.map (eΨF₀.hom.app (mkBounded W₁ a₁ b₁)))
              ((DerivedCategory.quotientCompQhIso Cfg).hom.app (Smap.obj W₁))
              (DerivedCategory.Q.map (Smap.map f))).symm)))
  -- Helper: if K ⊗ t is a quasi-iso between strictly bounded lattice complexes, Qlat.map t ∈ Wtor
  have qis_mem_Wtor : ∀ {W₁ W₂ : CochainComplex (LatticeCat R A) ℤ} (a b : ℤ)
      [W₁.IsStrictlyGE a] [W₁.IsStrictlyLE b] [W₂.IsStrictlyGE a] [W₂.IsStrictlyLE b]
      (t : W₁ ⟶ W₂), IsIso (DerivedCategory.Q.map (Smap.map t)) →
      Wtor (Qlat.map (mkBoundedMap a b a b t)) := by
    intro W₁ W₂ a b _ _ _ _ t ht
    let M := CochainComplex.mappingCone t
    let a' : ℤ := min (a - 1) a
    let b' : ℤ := max a' (max (b - 1) b)
    have : M.IsStrictlyGE a' :=
      CochainComplex.isStrictlyGE_mappingCone t a a a' (by omega) (by omega)
    have : M.IsStrictlyLE b' := isStrictlyLE_mappingCone t b b b' (by omega) (by omega)
    obtain ⟨ZM, hZMobj, gM, hM, hT⟩ := mappingCone_bounded_distTriang R A a b a b t
    have hTder := Qlat.map_distinguished _ hT
    -- Show Smap.obj M is acyclic via F₀.map_distinguished
    have hTF := DerivedCategory.Bounded.ι.map_distinguished _ (F₀.map_distinguished _ hT)
    have hFtIso : IsIso (DerivedCategory.Bounded.ι.map (F₀.map (mkBoundedMap a b a b t))) := by
      have hnat := DerivedCategory.quotientCompQhIso_hom_naturality (Smap.map t)
      let e₁ := (DerivedCategory.quotientCompQhIso Cfg).app (Smap.obj W₁)
      let e₂ := (DerivedCategory.quotientCompQhIso Cfg).app (Smap.obj W₂)
      have heq : Fraw.map (mkBoundedMap a b a b t) =
          e₁.hom ≫ DerivedCategory.Q.map (Smap.map t) ≫ e₂.inv := by
        apply (cancel_mono e₂.hom).1
        have hrhs : (e₁.hom ≫ DerivedCategory.Q.map (Smap.map t) ≫ e₂.inv) ≫ e₂.hom =
            e₁.hom ≫ DerivedCategory.Q.map (Smap.map t) := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact hnat.trans hrhs.symm
      change IsIso (Fraw.map (mkBoundedMap a b a b t))
      rw [heq]
      exact IsIso.comp_isIso' e₁.isIso_hom (IsIso.comp_isIso' ht e₂.isIso_inv)
    have hMZ0 : IsZero (DerivedCategory.Q.obj (Smap.obj M)) := by
      have h0 : IsZero (Fraw.obj ZM) := Triangle.isZero₃_of_isIso₁ _ hTF hFtIso
      have eFZM : Fraw.obj ZM ≅ Fraw.obj (mkBounded M a' b') :=
        DerivedCategory.Qh.mapIso
          (((scalarExtMod R K A).mapHomotopyCategory (ComplexShape.up ℤ)).mapIso (eqToIso hZMobj))
      exact IsZero.of_iso (IsZero.of_iso h0 eFZM.symm)
        ((DerivedCategory.quotientCompQhIso Cfg).app (Smap.obj M)).symm
    have hMac : ∀ n : ℤ, (Smap.obj M).ExactAt n := by
      intro n
      exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt (Smap.obj M)).1
        ((HomotopyCategory.mem_subcategoryAcyclic_iff _).2 (fun m => by
          have hm0 : IsZero ((DerivedCategory.homologyFunctor Cfg m).obj
              (DerivedCategory.Q.obj (Smap.obj M))) := Functor.map_isZero _ hMZ0
          exact IsZero.of_iso hm0
            (((DerivedCategory.homologyFunctorFactorsh Cfg m).app _).symm ≪≫
              (DerivedCategory.homologyFunctor Cfg m).mapIso
                ((DerivedCategory.quotientCompQhIso Cfg).app (Smap.obj M))))) n
    let k : ℕ := (b' - a').toNat
    have hk : a' + (k : ℤ) = b' := by omega
    have : M.IsStrictlyLE (a' + ↑k) := hk.symm ▸ ‹M.IsStrictlyLE b'›
    have hMtors : isRTorsion R (BoundedLatticeDerived R A) (Qlat.obj (mkBounded M a' b')) :=
      isRTorsion_of_extComplex_acyclic R K A k a' M hMac
    have eZM : ZM ≅ mkBounded M a' b' :=
      (homotopyBounded (LatticeCat R A)).fullyFaithfulι.preimageIso (eqToIso hZMobj)
    exact ⟨Qlat.obj ZM, _, _, hTder,
      (isRTorsion R (BoundedLatticeDerived R A)).prop_of_iso (Qlat.mapIso eZM).symm hMtors⟩
  have : F₁.Additive := (Localization.functor_additive_iff Qlat Wac F₁).2 inferInstance
  have hQΨadd : (Qtor ⋙ Ψ).Additive :=
    Functor.additive_of_iso (Localization.Lifting.iso Qtor Wtor F₁ Ψ).symm
  have : Ψ.Additive := (Localization.functor_additive_iff Qtor Wtor Ψ).2 hQΨadd
  obtain ⟨_, _⟩ := scalarExt_psi_isEquivalence R K A Ψ mkIso mkIso_nat qis_mem_Wtor
  have : Ψ.Faithful := scalarExt_psi_faithful R K A Ψ mkIso mkIso_nat qis_mem_Wtor
  have : Ψ.IsEquivalence := {}
  let Eqv : TorsQuot R (BoundedLatticeDerived R A) ≌
      DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] A)) := Ψ.asEquivalence
  exact ⟨Eqv, hcsΨ, htrΨ, inferInstanceAs (Ψ.Linear K)⟩

end ScalarExt

theorem main_proof :
    ∀ (R K B C : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      [Field K] [Algebra R K] [IsFractionRing R K]
      [Ring B] [Algebra R B] [Module.Finite R B] [Module.Free R B]
      [Ring C] [Algebra R C] [Module.Finite R C] [Module.Free R C],
      NonemptyLinearTriangulatedEquiv R
        (BoundedLatticeDerived R B) (BoundedLatticeDerived R C) →
      (let _ : IsNoetherianRing (K ⊗[R] B) := IsNoetherianRing.of_finite K (K ⊗[R] B)
       let _ : IsNoetherianRing (K ⊗[R] C) := IsNoetherianRing.of_finite K (K ⊗[R] C)
       let _ : HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] B)) :=
         HasDerivedCategory.standard _
       let _ : HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] C)) :=
         HasDerivedCategory.standard _
       NonemptyLinearTriangulatedEquiv K
         (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] B)))
         (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] C)))) := by
  intro R K B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBC
  dsimp only
  let : Linear K (TorsQuot R (BoundedLatticeDerived R B)) :=
    linearOfInvertible R K (fun Y _ hr => isIso_smul_id_torsQuot Y hr)
  let : Linear K (TorsQuot R (BoundedLatticeDerived R C)) :=
    linearOfInvertible R K (fun Y _ hr => isIso_smul_id_torsQuot Y hr)
  have : IsNoetherianRing (K ⊗[R] B) := IsNoetherianRing.of_finite K (K ⊗[R] B)
  have : IsNoetherianRing (K ⊗[R] C) := IsNoetherianRing.of_finite K (K ⊗[R] C)
  let : HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] B)) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] C)) :=
    HasDerivedCategory.standard _
  have : ∀ n : ℤ,
      (shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] B))) n).Additive :=
    fun n => shift_additive_fullSubcategory
      (DerivedCategory.TStructure.t :
        Triangulated.TStructure (DerivedCategory (FGModuleCat.{u} (K ⊗[R] B)))).bounded n
  have : ∀ n : ℤ,
      (shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] C))) n).Additive :=
    fun n => shift_additive_fullSubcategory
      (DerivedCategory.TStructure.t :
        Triangulated.TStructure (DerivedCategory (FGModuleCat.{u} (K ⊗[R] C)))).bounded n
  have hB := @symm_linearTriangulatedEquiv K _
    (TorsQuot R (BoundedLatticeDerived R B))
    (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] B)))
    _ _ _ _ _ _ _ _ _ _
    (fun n => shift_additive_torsQuot n)
    (fun n => shift_additive_fullSubcategory _ n)
    _ _ (scalarExt_derivedEquiv R K B)
  have hM := torsQuot_equiv R K hBC
  have hC := scalarExt_derivedEquiv R K C
  exact @compose_linearTriangulatedEquiv K _
    (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] B)))
    (TorsQuot R (BoundedLatticeDerived R C))
    (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] C)))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun n => shift_additive_fullSubcategory _ n)
    (fun n => shift_additive_torsQuot n)
    (fun n => shift_additive_fullSubcategory _ n) _ _ _
    (@compose_linearTriangulatedEquiv K _
      (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] B)))
      (TorsQuot R (BoundedLatticeDerived R B))
      (TorsQuot R (BoundedLatticeDerived R C))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun n => shift_additive_fullSubcategory _ n)
      (fun n => shift_additive_torsQuot n)
      (fun n => shift_additive_torsQuot n) _ _ _ hB hM) hC

end MO510324Proof

/-- An `R`-linear triangulated equivalence `D^b(L_B) ≌ D^b(L_C)` over a PID `R` with fraction field
`K` induces a `K`-linear triangulated equivalence `D^b((K ⊗[R] B)-mod) ≌ D^b((K ⊗[R] C)-mod)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_510324.main :=
  MO510324Proof.main_proof
