import OMAStatements.S_mo_285204
import Mathlib

/-!
# Disproof of MathOverflow 285204

We refute the universal claim of `OMA.S_mo_285204.main` using the abelian symmetric monoidal
category `C = FGModuleCat.{0} ℂ` of finite-dimensional complex vector spaces under `⊗_ℂ`.
Left and right tensor functors on `C` are exact (by rigidity and symmetry), and by a
self-contained proof of Cartier's theorem in characteristic zero together with finite-group
duality, the category `CommCocommHopf C` is equivalent to `FinAbCatᵒᵖ`, the opposite of the
abelian category of finite abelian groups. Hence `CommCocommHopf C` is abelian, yet it has
neither enough projectives nor enough injectives.
-/

namespace OMA.P_mo_285204

open CategoryTheory Limits MonoidalCategory
open scoped MonObj ComonObj HopfObj TensorProduct

/-! ### Section 1: The abelian category `FinAbCat` of finite abelian groups -/

/-- Object property picking out finite abelian groups in `AddCommGrpCat.{0}`. -/
abbrev isFinAb : ObjectProperty AddCommGrpCat.{0} := fun A => Finite A

/-- The category of finite abelian groups. -/
abbrev FinAbCat : Type 1 := isFinAb.FullSubcategory

instance (A : FinAbCat) : Finite A.obj := A.property

instance : isFinAb.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have : Finite X := hX
    exact Finite.of_equiv X
      { toFun := e.hom.hom
        invFun := e.inv.hom
        left_inv := fun x => congrArg (fun f : X ⟶ X => f.hom x) e.hom_inv_id
        right_inv := fun y => congrArg (fun f : Y ⟶ Y => f.hom y) e.inv_hom_id }

instance : isFinAb.ContainsZero where
  exists_zero :=
    ⟨AddCommGrpCat.of PUnit, AddCommGrpCat.isZero_of_subsingleton _, inferInstanceAs (Finite PUnit)⟩

instance : isFinAb.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    have : Finite Y := hY
    exact Finite.of_injective f.hom ((AddCommGrpCat.mono_iff_injective f).mp inferInstance)

instance : isFinAb.IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    have : Finite X := hX
    exact Finite.of_surjective f.hom ((AddCommGrpCat.epi_iff_surjective f).mp inferInstance)

instance : isFinAb.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩
        have hF : ∀ j : J, Finite (p.diag.obj ⟨j⟩) := fun j => p.prop_diag_obj ⟨j⟩
        let eval : X → ∀ j : J, p.diag.obj ⟨j⟩ := fun x j => (p.cone.π.app ⟨j⟩).hom x
        have hinj : Function.Injective eval := by
          intro a b hab
          let fa : AddCommGrpCat.of ℤ ⟶ X := AddCommGrpCat.ofHom (zmultiplesHom X a)
          let fb : AddCommGrpCat.of ℤ ⟶ X := AddCommGrpCat.ofHom (zmultiplesHom X b)
          have hfa_fb : fa = fb := p.isLimit.hom_ext fun ⟨j⟩ =>
            AddCommGrpCat.hom_ext (AddMonoidHom.ext fun k => by
              have hj : (p.cone.π.app ⟨j⟩).hom a = (p.cone.π.app ⟨j⟩).hom b := congrFun hab j
              change (p.cone.π.app ⟨j⟩).hom (k • a) = (p.cone.π.app ⟨j⟩).hom (k • b)
              rw [map_zsmul, map_zsmul, hj])
          have h1 := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ X => f.hom (1 : ℤ)) hfa_fb
          simpa [fa, fb] using h1
        exact Finite.of_injective eval hinj }

/-- Construct a `FinAbCat` object from a finite additive commutative group. -/
abbrev finAbOf (G : Type) [AddCommGroup G] [Finite G] : FinAbCat :=
  ⟨AddCommGrpCat.of G, inferInstanceAs (Finite G)⟩

/-- Construct a `FinAbCat` morphism from an additive group homomorphism. -/
abbrev finAbHom {G H : Type} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
    (f : G →+ H) : finAbOf G ⟶ finAbOf H :=
  isFinAb.homMk (AddCommGrpCat.ofHom f)

lemma finAbCat_not_enoughProjectives : ¬ EnoughProjectives FinAbCat := by
  intro hEP
  let Z2 : FinAbCat := finAbOf (ZMod 2)
  let pres := (EnoughProjectives.presentation Z2).some
  let P : FinAbCat := pres.p
  have hP : Projective P := pres.projective
  let p : P ⟶ Z2 := pres.f
  have hp : Epi p := pres.epi
  have hpsurj : Function.Surjective p.hom.hom := by
    have hepi : Epi (isFinAb.ι.map p) :=
      (isFinAb.preservesEpimorphisms_ι_of_isNormalMonoCategory).preserves p
    exact (AddCommGrpCat.epi_iff_surjective p.hom).mp hepi
  obtain ⟨x, hx⟩ := hpsurj (1 : ZMod 2)
  have hPfin : Finite P.obj := P.property
  let n : ℕ := Nat.card P.obj
  have hn_pos : 0 < n := Nat.card_pos (α := P.obj)
  have : NeZero (2 * n) := ⟨by omega⟩
  let Z2n : FinAbCat := finAbOf (ZMod (2 * n))
  let qHom : ZMod (2 * n) →+ ZMod 2 := (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)).toAddMonoidHom
  let q : Z2n ⟶ Z2 := finAbHom qHom
  have hqsurj : Function.Surjective qHom := fun y => ⟨(y.val : ZMod (2 * n)), by
    change ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) (y.val : ZMod (2 * n)) = y
    rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hqepi : Epi q := by
    have : Epi (isFinAb.ι.map q) := (AddCommGrpCat.epi_iff_surjective q.hom).mpr hqsurj
    exact isFinAb.ι.epi_of_epi_map this
  let g : P ⟶ Z2n := Projective.factorThru p q
  have hgq : g ≫ q = p := Projective.factorThru_comp p q
  have hqgx : qHom (g.hom.hom x) = 1 := by
    have := congrArg (fun (f : P ⟶ Z2) => f.hom.hom x) hgq
    simpa [q, Z2, Z2n, hx] using this
  have hnx : n • x = (0 : P.obj) := by
    let _ : Fintype P.obj := Fintype.ofFinite P.obj
    have hcard : Fintype.card P.obj = n := Nat.card_eq_fintype_card.symm
    have h0 := card_nsmul_eq_zero (x := x)
    rwa [hcard] at h0
  have hngx : n • (g.hom.hom x) = (0 : ZMod (2 * n)) := by
    rw [← map_nsmul, hnx, map_zero]
  have hdvd : (2 * n) ∣ n * (g.hom.hom x).val := by
    have h0 : ((n * (g.hom.hom x).val : ℕ) : ZMod (2 * n)) = 0 := by
      simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hngx
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  have h2dvd : 2 ∣ (g.hom.hom x).val := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : n * (g.hom.hom x).val = n * (2 * k) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hn_pos this
  have hq0 : qHom (g.hom.hom x) = 0 := by
    change ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) (g.hom.hom x) = 0
    rw [← ZMod.natCast_zmod_val (g.hom.hom x), map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h2dvd
  rw [hq0] at hqgx
  exact zero_ne_one hqgx

lemma finAbCat_not_enoughInjectives : ¬ EnoughInjectives FinAbCat := by
  intro hEI
  let Z2 : FinAbCat := finAbOf (ZMod 2)
  let pres := (EnoughInjectives.presentation Z2).some
  let I : FinAbCat := pres.J
  have hI : Injective I := pres.injective
  let i : Z2 ⟶ I := pres.f
  have hi : Mono i := pres.mono
  have hiinj : Function.Injective i.hom.hom := by
    have hmono : Mono (isFinAb.ι.map i) :=
      (isFinAb.preservesMonomorphisms_ι_of_isNormalEpiCategory).preserves i
    exact (AddCommGrpCat.mono_iff_injective i.hom).mp hmono
  have hIfin : Finite I.obj := I.property
  let n : ℕ := Nat.card I.obj
  have hn_pos : 0 < n := Nat.card_pos (α := I.obj)
  have : NeZero (2 * n) := ⟨by omega⟩
  let Z2n : FinAbCat := finAbOf (ZMod (2 * n))
  have hn_add : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
    have : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
    simpa [two_mul, Nat.cast_add] using this
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  let jHom : ZMod 2 →+ ZMod (2 * n) :=
    AddMonoidHom.mk' (fun x : ZMod 2 => if x = 0 then 0 else (n : ZMod (2 * n))) (by
      intro a b
      rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
      · rw [add_zero, if_pos rfl, add_zero]
      · rw [zero_add, if_pos rfl, if_neg h10, zero_add]
      · rw [add_zero, if_pos rfl, if_neg h10, add_zero]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11, if_pos rfl, if_neg h10, hn_add])
  let j : Z2 ⟶ Z2n := finAbHom jHom
  have hj0 : jHom 0 = 0 := by simp [jHom]
  have hj1 : jHom 1 = (n : ZMod (2 * n)) := by simp [jHom]
  have hjinj : Function.Injective jHom := by
    intro a b hab
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
    · rfl
    · exfalso
      have h0 : (0 : ZMod (2 * n)) = (n : ZMod (2 * n)) := by
        rw [← hj0, ← hj1]; exact hab
      have hdvd : (2 * n) ∣ n := (ZMod.natCast_eq_zero_iff n (2 * n)).mp h0.symm
      have hle : 2 * n ≤ n := Nat.le_of_dvd hn_pos hdvd
      omega
    · exfalso
      have h0 : (n : ZMod (2 * n)) = (0 : ZMod (2 * n)) := by
        rw [← hj1, ← hj0]; exact hab
      have hdvd : (2 * n) ∣ n := (ZMod.natCast_eq_zero_iff n (2 * n)).mp h0
      have hle : 2 * n ≤ n := Nat.le_of_dvd hn_pos hdvd
      omega
    · rfl
  have hjmono : Mono j := by
    have : Mono (isFinAb.ι.map j) := (AddCommGrpCat.mono_iff_injective j.hom).mpr hjinj
    exact isFinAb.ι.mono_of_mono_map this
  let h : Z2n ⟶ I := Injective.factorThru i j
  have hjh : j ≫ h = i := Injective.comp_factorThru i j
  have hi1 : i.hom.hom 1 = h.hom.hom (n : ZMod (2 * n)) := by
    have := congrArg (fun (f : Z2 ⟶ I) => f.hom.hom 1) hjh
    simpa [j, hj1] using this.symm
  have hnh : n • h.hom.hom (1 : ZMod (2 * n)) = (0 : I.obj) := by
    let _ : Fintype I.obj := Fintype.ofFinite I.obj
    have hcard : Fintype.card I.obj = n := Nat.card_eq_fintype_card.symm
    have h0 := card_nsmul_eq_zero (x := h.hom.hom (1 : ZMod (2 * n)))
    rwa [hcard] at h0
  have hi1_zero : i.hom.hom 1 = (0 : I.obj) := by
    rw [hi1]
    have hn1 : (n : ZMod (2 * n)) = n • (1 : ZMod (2 * n)) := by simp
    rw [hn1, map_nsmul, hnh]
  have h10 : (1 : ZMod 2) = 0 := hiinj (by rw [hi1_zero, map_zero])
  exact one_ne_zero h10

/-! ### Section 2: `FGModuleCat.{0} ℂ` has exact left and right tensor functors -/

abbrev FinVectC : Type 1 := FGModuleCat.{0} ℂ

lemma finVectC_tensorLeft_preservesLimits (X : FinVectC) :
    PreservesLimits (tensorLeft X) :=
  (tensorLeftAdjunction X (FGModuleCat.FGModuleCatDual ℂ X)).rightAdjoint_preservesLimits

lemma finVectC_tensorLeft_preservesFiniteLimits (X : FinVectC) :
    PreservesFiniteLimits (tensorLeft X) :=
  have := finVectC_tensorLeft_preservesLimits X
  inferInstance

lemma finVectC_tensorLeft_preservesFiniteColimits (X : FinVectC) :
    PreservesFiniteColimits (tensorLeft X) :=
  inferInstance

/-- Natural isomorphism `tensorRight X ≅ tensorLeft X` from symmetry. -/
noncomputable def tensorRightIsoTensorLeft (X : FinVectC) : tensorRight X ≅ tensorLeft X :=
  NatIso.ofComponents (fun Y => β_ Y X) (fun f =>
    BraidedCategory.braiding_naturality_left f X)

lemma finVectC_tensorRight_preservesFiniteLimits (X : FinVectC) :
    PreservesFiniteLimits (tensorRight X) :=
  have := finVectC_tensorLeft_preservesLimits X
  have := preservesLimits_of_natIso (tensorRightIsoTensorLeft X).symm
  inferInstance

lemma finVectC_tensorRight_preservesFiniteColimits (X : FinVectC) :
    PreservesFiniteColimits (tensorRight X) :=
  have := preservesColimits_of_natIso (tensorRightIsoTensorLeft X).symm
  inferInstance

/-! ### Section 3: Unbundled `ℂ`-Hopf algebra structure on `CommCocommHopf FinVectC` -/

lemma fg_tensorHom_apply {K L M N : FinVectC} (f : K ⟶ L) (g : M ⟶ N) (x : K) (y : M) :
    (f ⊗ₘ g).hom.hom (x ⊗ₜ[ℂ] y) = f.hom.hom x ⊗ₜ[ℂ] g.hom.hom y := rfl

lemma fg_whiskerLeft_apply (K : FinVectC) {M N : FinVectC} (g : M ⟶ N) (x : K) (y : M) :
    (K ◁ g).hom.hom (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] g.hom.hom y := rfl

lemma fg_whiskerRight_apply {K L : FinVectC} (f : K ⟶ L) (M : FinVectC) (x : K) (y : M) :
    (f ▷ M).hom.hom (x ⊗ₜ[ℂ] y) = f.hom.hom x ⊗ₜ[ℂ] y := rfl

lemma fg_whiskerLeft_eq (K : FinVectC) {M N : FinVectC} (g : M ⟶ N) :
    (K ◁ g).hom.hom = LinearMap.lTensor K g.hom.hom := rfl

lemma fg_whiskerRight_eq {K L : FinVectC} (f : K ⟶ L) (M : FinVectC) :
    (f ▷ M).hom.hom = LinearMap.rTensor M f.hom.hom := rfl

lemma fg_tensorHom_eq {K L M N : FinVectC} (f : K ⟶ L) (g : M ⟶ N) :
    (f ⊗ₘ g).hom.hom = TensorProduct.map f.hom.hom g.hom.hom := rfl

lemma fg_assoc_hom_eq (K L M : FinVectC) :
    (α_ K L M).hom.hom.hom = (TensorProduct.assoc ℂ K L M).toLinearMap := rfl

lemma fg_assoc_inv_eq (K L M : FinVectC) :
    (α_ K L M).inv.hom.hom = (TensorProduct.assoc ℂ K L M).symm.toLinearMap := rfl

lemma fg_lid_hom_eq (K : FinVectC) :
    (λ_ K).hom.hom.hom = (TensorProduct.lid ℂ K).toLinearMap := rfl

lemma fg_lid_inv_eq (K : FinVectC) :
    (λ_ K).inv.hom.hom = (TensorProduct.lid ℂ K).symm.toLinearMap := rfl

lemma fg_rid_hom_eq (K : FinVectC) :
    (ρ_ K).hom.hom.hom = (TensorProduct.rid ℂ K).toLinearMap := rfl

lemma fg_rid_inv_eq (K : FinVectC) :
    (ρ_ K).inv.hom.hom = (TensorProduct.rid ℂ K).symm.toLinearMap := rfl

lemma fg_braid_hom_eq (K L : FinVectC) :
    (β_ K L).hom.hom.hom = (TensorProduct.comm ℂ K L).toLinearMap := rfl

lemma fg_comp_apply {K L M : FinVectC} (f : K ⟶ L) (g : L ⟶ M) (x : K) :
    (f ≫ g).hom.hom x = g.hom.hom (f.hom.hom x) := rfl

lemma fg_tensorμ_apply (K L M N : FinVectC) (a : K) (b : L) (c : M) (d : N) :
    (tensorμ K L M N).hom.hom ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d)) =
    (a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] d) := by
  have h1 : (α_ K L (M ⊗ N)).hom.hom.hom ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d)) =
      a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d)) := rfl
  have h2 : (K ◁ (α_ L M N).inv).hom.hom (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) =
      a ⊗ₜ[ℂ] ((b ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] d) := rfl
  have h3 : (K ◁ ((β_ L M).hom ▷ N)).hom.hom (a ⊗ₜ[ℂ] ((b ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] d)) =
      a ⊗ₜ[ℂ] ((c ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] d) := rfl
  have h4 : (K ◁ (α_ M L N).hom).hom.hom (a ⊗ₜ[ℂ] ((c ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] d)) =
      a ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] d)) := rfl
  have h5 : (α_ K M (L ⊗ N)).inv.hom.hom (a ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] d))) =
      (a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] d) := rfl
  simp only [tensorμ, fg_comp_apply]
  rw [h1, h2, h3, h4, h5]

/-- Helper to prove equality of morphisms in `FinVectC` from pointwise equality on carriers. -/
lemma fg_hom_ext_apply {K L : FinVectC} {f g : K ⟶ L} (h : ∀ x : K, f.hom.hom x = g.hom.hom x) :
    f = g :=
  FGModuleCat.hom_ext (LinearMap.ext h)

/-- Helper for equality of morphisms from a tensor product in `FinVectC`. -/
lemma fg_hom_ext_tmul {K L M : FinVectC} {f g : K ⊗ L ⟶ M}
    (h : ∀ (x : K) (y : L), f.hom.hom (x ⊗ₜ[ℂ] y) = g.hom.hom (x ⊗ₜ[ℂ] y)) : f = g :=
  FGModuleCat.hom_ext (TensorProduct.ext' h)

/-- Lift a `ℂ`-linear map directly to a morphism `K ⟶ L` in `FinVectC` without re-wrapping `of`. -/
noncomputable def fgHom {K L : FinVectC} (f : K →ₗ[ℂ] L) : K ⟶ L :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

/-- Lift a `ℂ`-linear equivalence directly to an isomorphism `K ≅ L` in `FinVectC`. -/
noncomputable def fgIso {K L : FinVectC} (e : K ≃ₗ[ℂ] L) : K ≅ L where
  hom := fgHom e.toLinearMap
  inv := fgHom e.symm.toLinearMap
  hom_inv_id := fg_hom_ext_apply fun x => e.left_inv x
  inv_hom_id := fg_hom_ext_apply fun y => e.right_inv y

abbrev HCat : Type 1 := OMA.S_mo_285204.CommCocommHopf FinVectC

/-- Unbundled carrier type of `A : HCat` (structure wrapper preventing `Module` diamonds). -/
structure Carrier (A : HCat) where
  /-- The underlying vector in `A.X`. -/
  val : A.X

lemma Carrier.ext {A : HCat} {x y : Carrier A} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- The unit element `1 ∈ Carrier A`. -/
noncomputable def cOne (A : HCat) : Carrier A := ⟨(η[A.X]).hom.hom (1 : ℂ)⟩

/-- Multiplication on `Carrier A` induced by `μ[A.X]`. -/
noncomputable def cMul (A : HCat) (x y : Carrier A) : Carrier A :=
  ⟨(μ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] y.val)⟩

lemma cMul_assoc (A : HCat) (x y z : Carrier A) :
    cMul A (cMul A x y) z = cMul A x (cMul A y z) := by
  apply Carrier.ext
  have h := congrArg (fun f : (A.X ⊗ A.X) ⊗ A.X ⟶ A.X =>
    f.hom.hom ((x.val ⊗ₜ[ℂ] y.val) ⊗ₜ[ℂ] z.val)) (MonObj.mul_assoc (X := A.X))
  change (μ[A.X]).hom.hom ((μ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] y.val) ⊗ₜ[ℂ] z.val) =
    (μ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] (μ[A.X]).hom.hom (y.val ⊗ₜ[ℂ] z.val))
  have hL : ((μ[A.X] ▷ A.X) ≫ μ[A.X]).hom.hom ((x.val ⊗ₜ[ℂ] y.val) ⊗ₜ[ℂ] z.val) =
      (μ[A.X]).hom.hom ((μ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] y.val) ⊗ₜ[ℂ] z.val) := rfl
  have hR : ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X]) ≫ μ[A.X]).hom.hom
      ((x.val ⊗ₜ[ℂ] y.val) ⊗ₜ[ℂ] z.val) =
      (μ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] (μ[A.X]).hom.hom (y.val ⊗ₜ[ℂ] z.val)) := rfl
  rw [← hL, ← hR]
  exact h

lemma cMul_comm (A : HCat) (x y : Carrier A) : cMul A x y = cMul A y x := by
  apply Carrier.ext
  have h := congrArg (fun f : A.X ⊗ A.X ⟶ A.X =>
    f.hom.hom (x.val ⊗ₜ[ℂ] y.val)) (IsCommMonObj.mul_comm (X := A.X))
  have hL : ((β_ A.X A.X).hom ≫ μ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] y.val) =
      (μ[A.X]).hom.hom (y.val ⊗ₜ[ℂ] x.val) := rfl
  change (μ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] y.val) = (μ[A.X]).hom.hom (y.val ⊗ₜ[ℂ] x.val)
  rw [← hL]
  exact h.symm

lemma cOne_mul (A : HCat) (x : Carrier A) : cMul A (cOne A) x = x := by
  apply Carrier.ext
  have h := congrArg (fun f : 𝟙_ FinVectC ⊗ A.X ⟶ A.X =>
    f.hom.hom ((1 : ℂ) ⊗ₜ[ℂ] x.val)) (MonObj.one_mul (X := A.X))
  have hL : ((η[A.X] ▷ A.X) ≫ μ[A.X]).hom.hom ((1 : ℂ) ⊗ₜ[ℂ] x.val) =
      (μ[A.X]).hom.hom ((η[A.X]).hom.hom (1 : ℂ) ⊗ₜ[ℂ] x.val) := rfl
  have hR : (λ_ A.X).hom.hom.hom ((1 : ℂ) ⊗ₜ[ℂ] x.val) = x.val := by
    change (1 : ℂ) • x.val = x.val
    exact one_smul ℂ x.val
  change (μ[A.X]).hom.hom ((η[A.X]).hom.hom (1 : ℂ) ⊗ₜ[ℂ] x.val) = x.val
  rw [← hL, h, hR]

lemma cMul_one (A : HCat) (x : Carrier A) : cMul A x (cOne A) = x := by
  rw [cMul_comm, cOne_mul]

noncomputable instance (A : HCat) : CommRing (Carrier A) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := Carrier.ext (add_assoc x.val y.val z.val)
  zero_add x := Carrier.ext (zero_add x.val)
  add_zero x := Carrier.ext (add_zero x.val)
  nsmul_zero x := Carrier.ext (zero_nsmul x.val)
  nsmul_succ n x := Carrier.ext (succ_nsmul x.val n)
  zsmul_zero' x := Carrier.ext (zero_zsmul x.val)
  zsmul_succ' n x := Carrier.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := Carrier.ext (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := Carrier.ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := Carrier.ext (sub_eq_add_neg x.val y.val)
  add_comm x y := Carrier.ext (add_comm x.val y.val)
  one := cOne A
  mul := cMul A
  mul_assoc := cMul_assoc A
  one_mul := cOne_mul A
  mul_one := cMul_one A
  left_distrib x y z := Carrier.ext (by
    change (μ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] (y.val + z.val)) = _
    rw [TensorProduct.tmul_add, map_add]; rfl)
  right_distrib x y z := Carrier.ext (by
    change (μ[A.X]).hom.hom ((x.val + y.val) ⊗ₜ[ℂ] z.val) = _
    rw [TensorProduct.add_tmul, map_add]; rfl)
  zero_mul x := Carrier.ext (by
    change (μ[A.X]).hom.hom (0 ⊗ₜ[ℂ] x.val) = 0
    rw [TensorProduct.zero_tmul, map_zero])
  mul_zero x := Carrier.ext (by
    change (μ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] 0) = 0
    rw [TensorProduct.tmul_zero, map_zero])
  mul_comm := cMul_comm A

noncomputable instance (A : HCat) : Algebra ℂ (Carrier A) where
  smul r x := ⟨r • x.val⟩
  algebraMap :=
    { toFun := fun r => ⟨r • (cOne A).val⟩
      map_one' := Carrier.ext (one_smul ℂ (cOne A).val)
      map_mul' := fun r s => Carrier.ext (by
        change (r * s) • (cOne A).val =
          (μ[A.X]).hom.hom ((r • (cOne A).val) ⊗ₜ[ℂ] (s • (cOne A).val))
        rw [TensorProduct.smul_tmul_smul, map_smul]
        have h1 : (μ[A.X]).hom.hom ((cOne A).val ⊗ₜ[ℂ] (cOne A).val) = (cOne A).val :=
          congrArg Carrier.val (cOne_mul A (cOne A))
        rw [h1])
      map_zero' := Carrier.ext (zero_smul ℂ (cOne A).val)
      map_add' := fun r s => Carrier.ext (add_smul r s (cOne A).val) }
  commutes' r x := mul_comm _ x
  smul_def' r x := Carrier.ext (by
    change r • x.val = (μ[A.X]).hom.hom ((r • (cOne A).val) ⊗ₜ[ℂ] x.val)
    rw [← TensorProduct.smul_tmul', map_smul]
    have h1 : (μ[A.X]).hom.hom ((cOne A).val ⊗ₜ[ℂ] x.val) = x.val :=
      congrArg Carrier.val (cOne_mul A x)
    rw [h1])

/-- Linear equivalence identifying `A.X` with `Carrier A`. -/
noncomputable def toCarrier (A : HCat) : A.X ≃ₗ[ℂ] Carrier A where
  toFun := Carrier.mk
  invFun := Carrier.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (A : HCat) : Module.Finite ℂ (Carrier A) :=
  Module.Finite.equiv (toCarrier A)

/-- Comultiplication linear map `Carrier A →ₗ[ℂ] Carrier A ⊗[ℂ] Carrier A`. -/
noncomputable def cComul (A : HCat) : Carrier A →ₗ[ℂ] Carrier A ⊗[ℂ] Carrier A :=
  (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap).comp
    ((Δ[A.X]).hom.hom.comp (toCarrier A).symm.toLinearMap)

/-- Counit linear map `Carrier A →ₗ[ℂ] ℂ`. -/
noncomputable def cCounit (A : HCat) : Carrier A →ₗ[ℂ] ℂ :=
  (ε[A.X]).hom.hom.comp (toCarrier A).symm.toLinearMap

/-- Antipode linear map `Carrier A →ₗ[ℂ] Carrier A`. -/
noncomputable def cAntipode (A : HCat) : Carrier A →ₗ[ℂ] Carrier A :=
  (toCarrier A).toLinearMap.comp ((𝒮[A.X]).hom.hom.comp (toCarrier A).symm.toLinearMap)

/-- Multiplication linear map `Carrier A ⊗[ℂ] Carrier A →ₗ[ℂ] Carrier A`. -/
noncomputable def cMulLM (A : HCat) : Carrier A ⊗[ℂ] Carrier A →ₗ[ℂ] Carrier A :=
  (toCarrier A).toLinearMap.comp
    ((μ[A.X]).hom.hom.comp
      (TensorProduct.map (toCarrier A).symm.toLinearMap (toCarrier A).symm.toLinearMap))

lemma cMulLM_tmul (A : HCat) (x y : Carrier A) : cMulLM A (x ⊗ₜ[ℂ] y) = x * y := rfl

lemma cCounit_one (A : HCat) : cCounit A 1 = 1 := by
  have h := congrArg (fun f : 𝟙_ FinVectC ⟶ 𝟙_ FinVectC => f.hom.hom (1 : ℂ))
    (BimonObj.one_counit A.X)
  exact h

lemma cCounit_mul (A : HCat) (x y : Carrier A) :
    cCounit A (x * y) = cCounit A x * cCounit A y := by
  have h := congrArg (fun f : A.X ⊗ A.X ⟶ 𝟙_ FinVectC => f.hom.hom (x.val ⊗ₜ[ℂ] y.val))
    (BimonObj.mul_counit A.X)
  have hL : (μ[A.X] ≫ ε[A.X]).hom.hom (x.val ⊗ₜ[ℂ] y.val) = cCounit A (x * y) := rfl
  have hR : (ε[A.X ⊗ A.X]).hom.hom (x.val ⊗ₜ[ℂ] y.val) = cCounit A x * cCounit A y := by
    change ((ε[A.X] ⊗ₘ ε[A.X]) ≫ (λ_ (𝟙_ FinVectC)).hom).hom.hom (x.val ⊗ₜ[ℂ] y.val) = _
    rw [fg_comp_apply, fg_tensorHom_apply, fg_lid_hom_eq]
    change cCounit A x • cCounit A y = cCounit A x * cCounit A y
    rfl
  rw [← hL, h, hR]

/-- Counit as a `ℂ`-algebra homomorphism `Carrier A →ₐ[ℂ] ℂ`. -/
noncomputable def cCounitAlgHom (A : HCat) : Carrier A →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap (cCounit A) (cCounit_one A) (cCounit_mul A)

lemma cComul_one (A : HCat) : cComul A 1 = (1 : Carrier A) ⊗ₜ[ℂ] (1 : Carrier A) := by
  have h := congrArg (fun f : 𝟙_ FinVectC ⟶ A.X ⊗ A.X => f.hom.hom (1 : ℂ))
    (BimonObj.one_comul A.X)
  have hR : (η[A.X ⊗ A.X]).hom.hom (1 : ℂ) = (1 : Carrier A).val ⊗ₜ[ℂ] (1 : Carrier A).val := by
    change ((λ_ (𝟙_ FinVectC)).inv ≫ (η[A.X] ⊗ₘ η[A.X])).hom.hom (1 : ℂ) = _
    rw [fg_comp_apply, fg_lid_inv_eq]
    change (η[A.X] ⊗ₘ η[A.X]).hom.hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = _
    rw [fg_tensorHom_apply]
    rfl
  change TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
    ((η[A.X] ≫ Δ[A.X]).hom.hom (1 : ℂ)) = _
  rw [h, hR, TensorProduct.map_tmul]
  rfl

lemma cComul_mul (A : HCat) (x y : Carrier A) :
    cComul A (x * y) = cComul A x * cComul A y := by
  have h := congrArg (fun f : A.X ⊗ A.X ⟶ A.X ⊗ A.X => f.hom.hom (x.val ⊗ₜ[ℂ] y.val))
    (BimonObj.mul_comul A.X)
  let Φ : A.X ⊗[ℂ] A.X →ₗ[ℂ] Carrier A ⊗[ℂ] Carrier A :=
    TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
  have hmul : ∀ (u v : A.X ⊗[ℂ] A.X),
      Φ (((tensorμ A.X A.X A.X A.X ≫ (μ[A.X] ⊗ₘ μ[A.X])) :
        (A.X ⊗ A.X) ⊗ (A.X ⊗ A.X) ⟶ A.X ⊗ A.X).hom.hom (u ⊗ₜ[ℂ] v)) = Φ u * Φ v := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, zero_mul]
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
      | tmul c d =>
        change Φ ((μ[A.X] ⊗ₘ μ[A.X]).hom.hom ((tensorμ A.X A.X A.X A.X).hom.hom
          ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d)))) = _
        rw [fg_tensorμ_apply, fg_tensorHom_apply]
        simp only [Φ, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        rfl
      | add v1 v2 ih1 ih2 =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, mul_add, ih1, ih2]
    | add u1 u2 ih1 ih2 =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, add_mul, ih1, ih2]
  change Φ ((μ[A.X] ≫ Δ[A.X]).hom.hom (x.val ⊗ₜ[ℂ] y.val)) = _
  rw [h]
  change Φ (((tensorμ A.X A.X A.X A.X ≫ (μ[A.X] ⊗ₘ μ[A.X])) :
    ((A.X ⊗ A.X : FinVectC) ⊗ (A.X ⊗ A.X : FinVectC) : FinVectC) ⟶
      (A.X ⊗ A.X : FinVectC)).hom.hom
    (((Δ[A.X]).hom.hom x.val) ⊗ₜ[ℂ] ((Δ[A.X]).hom.hom y.val))) = _
  rw [hmul]
  rfl

/-- Comultiplication as a `ℂ`-algebra homomorphism `Carrier A →ₐ[ℂ] Carrier A ⊗[ℂ] Carrier A`. -/
noncomputable def cComulAlgHom (A : HCat) : Carrier A →ₐ[ℂ] Carrier A ⊗[ℂ] Carrier A :=
  AlgHom.ofLinearMap (cComul A) (cComul_one A) (cComul_mul A)

lemma cComul_counit_right (A : HCat) (x : Carrier A) :
    (TensorProduct.rid ℂ (Carrier A)).toLinearMap
      ((LinearMap.lTensor (Carrier A) (cCounit A)) (cComul A x)) = x := by
  have h := congrArg (fun f : A.X ⟶ A.X ⊗ 𝟙_ FinVectC => f.hom.hom x.val)
    (ComonObj.comul_counit (X := A.X))
  have haux : ∀ t : A.X ⊗[ℂ] A.X,
      (TensorProduct.rid ℂ (Carrier A)).toLinearMap
        ((LinearMap.lTensor (Carrier A) (cCounit A))
          (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap t)) =
      toCarrier A ((TensorProduct.rid ℂ A.X).toLinearMap
        ((LinearMap.lTensor A.X (ε[A.X]).hom.hom) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  change (TensorProduct.rid ℂ (Carrier A)).toLinearMap
    ((LinearMap.lTensor (Carrier A) (cCounit A))
      (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
        ((Δ[A.X]).hom.hom x.val))) = x
  rw [haux]
  have h' : (LinearMap.lTensor A.X (ε[A.X]).hom.hom) ((Δ[A.X]).hom.hom x.val) =
      (TensorProduct.rid ℂ A.X).symm x.val := h
  rw [h']
  apply Carrier.ext
  exact (TensorProduct.rid ℂ A.X).apply_symm_apply x.val

lemma cComul_counit_left (A : HCat) (x : Carrier A) :
    (TensorProduct.lid ℂ (Carrier A)).toLinearMap
      ((LinearMap.rTensor (Carrier A) (cCounit A)) (cComul A x)) = x := by
  have h := congrArg (fun f : A.X ⟶ 𝟙_ FinVectC ⊗ A.X => f.hom.hom x.val)
    (ComonObj.counit_comul (X := A.X))
  have haux : ∀ t : A.X ⊗[ℂ] A.X,
      (TensorProduct.lid ℂ (Carrier A)).toLinearMap
        ((LinearMap.rTensor (Carrier A) (cCounit A))
          (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap t)) =
      toCarrier A ((TensorProduct.lid ℂ A.X).toLinearMap
        ((LinearMap.rTensor A.X (ε[A.X]).hom.hom) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  change (TensorProduct.lid ℂ (Carrier A)).toLinearMap
    ((LinearMap.rTensor (Carrier A) (cCounit A))
      (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
        ((Δ[A.X]).hom.hom x.val))) = x
  rw [haux]
  have h' : (LinearMap.rTensor A.X (ε[A.X]).hom.hom) ((Δ[A.X]).hom.hom x.val) =
      (TensorProduct.lid ℂ A.X).symm x.val := h
  rw [h']
  apply Carrier.ext
  exact (TensorProduct.lid ℂ A.X).apply_symm_apply x.val

lemma cComul_coassoc (A : HCat) (x : Carrier A) :
    (TensorProduct.assoc ℂ (Carrier A) (Carrier A) (Carrier A)).toLinearMap
      ((LinearMap.rTensor (Carrier A) (cComul A)) (cComul A x)) =
      (LinearMap.lTensor (Carrier A) (cComul A)) (cComul A x) := by
  let T3 : A.X ⊗[ℂ] (A.X ⊗[ℂ] A.X) →ₗ[ℂ] Carrier A ⊗[ℂ] (Carrier A ⊗[ℂ] Carrier A) :=
    TensorProduct.map (toCarrier A).toLinearMap
      (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap)
  have hL : ∀ t : A.X ⊗[ℂ] A.X,
      (TensorProduct.assoc ℂ (Carrier A) (Carrier A) (Carrier A)).toLinearMap
        ((LinearMap.rTensor (Carrier A) (cComul A))
          (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap t)) =
      T3 ((TensorProduct.assoc ℂ A.X A.X A.X).toLinearMap
        ((LinearMap.rTensor A.X (Δ[A.X]).hom.hom) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
      change (TensorProduct.assoc ℂ (Carrier A) (Carrier A) (Carrier A)).toLinearMap
        ((TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
          ((Δ[A.X]).hom.hom a)) ⊗ₜ[ℂ] toCarrier A b) = _
      generalize (Δ[A.X]).hom.hom a = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a1 a2 => rfl
      | add u1 u2 ih1 ih2 =>
        simp only [map_add, TensorProduct.add_tmul]
        rw [ih1, ih2]
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  have hR : ∀ t : A.X ⊗[ℂ] A.X,
      (LinearMap.lTensor (Carrier A) (cComul A))
        (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap t) =
      T3 ((LinearMap.lTensor A.X (Δ[A.X]).hom.hom) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  change (TensorProduct.assoc ℂ (Carrier A) (Carrier A) (Carrier A)).toLinearMap
    ((LinearMap.rTensor (Carrier A) (cComul A))
      (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
        ((Δ[A.X]).hom.hom x.val))) =
    (LinearMap.lTensor (Carrier A) (cComul A))
      (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
        ((Δ[A.X]).hom.hom x.val))
  rw [hL, hR]
  have h := congrArg (fun f : A.X ⟶ A.X ⊗ (A.X ⊗ A.X) => f.hom.hom x.val)
    (ComonObj.comul_assoc (X := A.X))
  exact congrArg T3 h.symm

lemma cComul_comm (A : HCat) (x : Carrier A) :
    (TensorProduct.comm ℂ (Carrier A) (Carrier A)).toLinearMap (cComul A x) = cComul A x := by
  have haux : ∀ t : A.X ⊗[ℂ] A.X,
      (TensorProduct.comm ℂ (Carrier A) (Carrier A)).toLinearMap
        (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap t) =
      TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
        ((TensorProduct.comm ℂ A.X A.X).toLinearMap t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  change (TensorProduct.comm ℂ (Carrier A) (Carrier A)).toLinearMap
    (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
      ((Δ[A.X]).hom.hom x.val)) = _
  rw [haux]
  have h := congrArg (fun f : A.X ⟶ A.X ⊗ A.X => f.hom.hom x.val)
    (IsCommComonObj.comul_comm (X := A.X))
  exact congrArg (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap) h

/-- Extract the underlying morphism `A.X ⟶ B.X` in `FinVectC` of `f : A ⟶ B` in `HCat`. -/
def homBase {A B : HCat} (f : A ⟶ B) : A.X ⟶ B.X := f.hom.hom.hom.hom

lemma homBase_isMonHom {A B : HCat} (f : A ⟶ B) : IsMonHom (homBase f) :=
  ((Bimon.toMon FinVectC).map f.hom.hom).isMonHom_hom

lemma homBase_isComonHom {A B : HCat} (f : A ⟶ B) : IsComonHom (homBase f) :=
  ((Bimon.toComon FinVectC).map f.hom.hom).isComonHom_hom

/-- Underlying `ℂ`-algebra hom of a morphism in `HCat`. -/
noncomputable def homToAlgHom {A B : HCat} (f : A ⟶ B) : Carrier A →ₐ[ℂ] Carrier B :=
  have := homBase_isMonHom f
  AlgHom.ofLinearMap
    ((toCarrier B).toLinearMap.comp ((homBase f).hom.hom.comp (toCarrier A).symm.toLinearMap))
    (Carrier.ext (by
      have h := congrArg (fun g : 𝟙_ FinVectC ⟶ B.X => g.hom.hom (1 : ℂ))
        (IsMonHom.one_hom (f := homBase f))
      exact h))
    (fun x y => Carrier.ext (by
      have h := congrArg (fun g : A.X ⊗ A.X ⟶ B.X => g.hom.hom (x.val ⊗ₜ[ℂ] y.val))
        (IsMonHom.mul_hom (f := homBase f))
      exact h))

/-! ### Section 4: Character group `CharMul A` and functor `charFunctor : HCat ⥤ FinAbCatᵒᵖ` -/

/-- Multiplicative convolution on `Carrier A →ₐ[ℂ] ℂ`. -/
noncomputable def convMul {A : HCat} (χ ψ : Carrier A →ₐ[ℂ] ℂ) : Carrier A →ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.lmul' ℂ).comp
    ((Algebra.TensorProduct.map χ ψ).comp (cComulAlgHom A))

lemma convMul_apply {A : HCat} (χ ψ : Carrier A →ₐ[ℂ] ℂ) (x : Carrier A) :
    convMul χ ψ x =
      (TensorProduct.lift (LinearMap.mul ℂ ℂ))
        ((TensorProduct.map χ.toLinearMap ψ.toLinearMap) (cComul A x)) := by
  change (Algebra.TensorProduct.lmul' ℂ)
      ((Algebra.TensorProduct.map χ ψ) (cComul A x)) = _
  generalize cComul A x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]

lemma convMul_one_right {A : HCat} (χ : Carrier A →ₐ[ℂ] ℂ) :
    convMul χ (cCounitAlgHom A) = χ := by
  ext x
  rw [convMul_apply]
  have hr : ∀ t : Carrier A ⊗[ℂ] Carrier A,
      (TensorProduct.lift (LinearMap.mul ℂ ℂ))
        ((TensorProduct.map χ.toLinearMap (cCounitAlgHom A).toLinearMap) t) =
      χ ((TensorProduct.rid ℂ (Carrier A)).toLinearMap
        ((LinearMap.lTensor (Carrier A) (cCounit A)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change χ a * cCounit A b = χ (cCounit A b • a)
      rw [map_smul, smul_eq_mul, mul_comm]
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  rw [hr, cComul_counit_right]

lemma convMul_one_left {A : HCat} (χ : Carrier A →ₐ[ℂ] ℂ) :
    convMul (cCounitAlgHom A) χ = χ := by
  ext x
  rw [convMul_apply]
  have hl : ∀ t : Carrier A ⊗[ℂ] Carrier A,
      (TensorProduct.lift (LinearMap.mul ℂ ℂ))
        ((TensorProduct.map (cCounitAlgHom A).toLinearMap χ.toLinearMap) t) =
      χ ((TensorProduct.lid ℂ (Carrier A)).toLinearMap
        ((LinearMap.rTensor (Carrier A) (cCounit A)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change cCounit A a * χ b = χ (cCounit A a • b)
      rw [map_smul, smul_eq_mul]
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  rw [hl, cComul_counit_left]

lemma convMul_comm {A : HCat} (χ ψ : Carrier A →ₐ[ℂ] ℂ) :
    convMul χ ψ = convMul ψ χ := by
  ext x
  rw [convMul_apply, convMul_apply]
  conv_lhs => rw [← cComul_comm A x]
  generalize cComul A x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]

lemma convMul_assoc {A : HCat} (χ ψ ξ : Carrier A →ₐ[ℂ] ℂ) :
    convMul (convMul χ ψ) ξ = convMul χ (convMul ψ ξ) := by
  ext x
  rw [convMul_apply, convMul_apply]
  let mul3 : (Carrier A ⊗[ℂ] (Carrier A ⊗[ℂ] Carrier A)) →ₗ[ℂ] ℂ :=
    TensorProduct.lift
      { toFun := fun a =>
          TensorProduct.lift
            { toFun := fun b =>
                { toFun := fun c => χ a * ψ b * ξ c
                  map_add' := fun c1 c2 => by simp [mul_add]
                  map_smul' := fun r c => by simp [mul_left_comm] }
              map_add' := fun b1 b2 => by ext c; simp [add_mul, mul_add]
              map_smul' := fun r b => by ext c; simp [mul_left_comm, mul_assoc] }
        map_add' := fun a1 a2 => by
          apply TensorProduct.ext'; intro b c; simp [add_mul]
        map_smul' := fun r a => by
          apply TensorProduct.ext'; intro b c; simp [mul_assoc] }
  have hL : ∀ t : Carrier A ⊗[ℂ] Carrier A,
      (TensorProduct.lift (LinearMap.mul ℂ ℂ))
        ((TensorProduct.map (convMul χ ψ).toLinearMap ξ.toLinearMap) t) =
      mul3 ((TensorProduct.assoc ℂ (Carrier A) (Carrier A) (Carrier A)).toLinearMap
        ((LinearMap.rTensor (Carrier A) (cComul A)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      change convMul χ ψ a * ξ c = _
      rw [convMul_apply, LinearMap.rTensor_tmul]
      generalize cComul A a = u
      induction u using TensorProduct.induction_on with
      | zero =>
        simp only [map_zero, zero_mul, TensorProduct.zero_tmul]
      | tmul a1 a2 =>
        change (χ a1 * ψ a2) * ξ c = _
        simp [mul3]
      | add u1 u2 ih1 ih2 =>
        simp only [map_add, add_mul, TensorProduct.add_tmul]
        rw [ih1, ih2]
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  have hR : ∀ t : Carrier A ⊗[ℂ] Carrier A,
      (TensorProduct.lift (LinearMap.mul ℂ ℂ))
        ((TensorProduct.map χ.toLinearMap (convMul ψ ξ).toLinearMap) t) =
      mul3 ((LinearMap.lTensor (Carrier A) (cComul A)) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change χ a * convMul ψ ξ b = _
      rw [convMul_apply, LinearMap.lTensor_tmul]
      generalize cComul A b = u
      induction u using TensorProduct.induction_on with
      | zero =>
        simp only [map_zero, mul_zero, TensorProduct.tmul_zero]
      | tmul b1 b2 =>
        change χ a * (ψ b1 * ξ b2) = _
        simp [mul3, mul_assoc]
      | add u1 u2 ih1 ih2 =>
        simp only [map_add, mul_add, TensorProduct.tmul_add]
        rw [ih1, ih2]
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  rw [hL, cComul_coassoc, ← hR]

lemma cAntipode_one (A : HCat) : cAntipode A 1 = 1 := by
  apply Carrier.ext
  have h := congrArg (fun f : 𝟙_ FinVectC ⟶ A.X => f.hom.hom (1 : ℂ))
    (HopfObj.one_antipode A.X)
  exact h

lemma cAntipode_mul (A : HCat) (x y : Carrier A) :
    cAntipode A (x * y) = cAntipode A x * cAntipode A y := by
  have h := congrArg (fun f : A.X ⊗ A.X ⟶ A.X => f.hom.hom (x.val ⊗ₜ[ℂ] y.val))
    (HopfObj.mul_antipode A.X)
  have h' : cAntipode A (x * y) = cAntipode A y * cAntipode A x := Carrier.ext h
  rw [h', mul_comm]

/-- Antipode as a `ℂ`-algebra endomorphism of `Carrier A`. -/
noncomputable def cAntipodeAlgHom (A : HCat) : Carrier A →ₐ[ℂ] Carrier A :=
  AlgHom.ofLinearMap (cAntipode A) (cAntipode_one A) (cAntipode_mul A)

lemma convMul_inv_left {A : HCat} (χ : Carrier A →ₐ[ℂ] ℂ) :
    convMul (χ.comp (cAntipodeAlgHom A)) χ = cCounitAlgHom A := by
  ext x
  rw [convMul_apply]
  have h1 : ∀ t : Carrier A ⊗[ℂ] Carrier A,
      (TensorProduct.lift (LinearMap.mul ℂ ℂ))
        ((TensorProduct.map (χ.comp (cAntipodeAlgHom A)).toLinearMap χ.toLinearMap) t) =
      χ (cMulLM A ((LinearMap.rTensor (Carrier A) (cAntipode A)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change χ (cAntipode A a) * χ b = χ (cAntipode A a * b)
      rw [map_mul]
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  rw [h1]
  have hant := congrArg (fun f : A.X ⟶ A.X => f.hom.hom x.val) (HopfObj.antipode_left A.X)
  have haux : ∀ t : A.X ⊗[ℂ] A.X,
      cMulLM A ((LinearMap.rTensor (Carrier A) (cAntipode A))
        (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap t)) =
      toCarrier A ((μ[A.X]).hom.hom ((LinearMap.rTensor A.X (𝒮[A.X]).hom.hom) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  have hant' : cMulLM A ((LinearMap.rTensor (Carrier A) (cAntipode A)) (cComul A x)) =
      cCounit A x • (1 : Carrier A) := by
    change cMulLM A ((LinearMap.rTensor (Carrier A) (cAntipode A))
      (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap
        ((Δ[A.X]).hom.hom x.val))) = _
    rw [haux]
    apply Carrier.ext
    change (Δ[A.X] ≫ (𝒮[A.X] ▷ A.X) ≫ μ[A.X]).hom.hom x.val = cCounit A x • (cOne A).val
    rw [hant]
    change (η[A.X]).hom.hom (cCounit A x) = cCounit A x • (η[A.X]).hom.hom (1 : ℂ)
    have := (η[A.X]).hom.hom.map_smul (cCounit A x) (1 : ℂ)
    simpa using this
  rw [hant', map_smul, map_one, smul_eq_mul, mul_one]
  rfl

/-- The multiplicative group of `ℂ`-algebra homomorphisms `Carrier A →ₐ[ℂ] ℂ`. -/
structure CharMul (A : HCat) where
  hom : Carrier A →ₐ[ℂ] ℂ

lemma CharMul.ext {A : HCat} {x y : CharMul A} (h : x.hom = y.hom) : x = y := by
  cases x; cases y; congr

noncomputable instance (A : HCat) : CommGroup (CharMul A) where
  one := ⟨cCounitAlgHom A⟩
  mul x y := ⟨convMul x.hom y.hom⟩
  inv x := ⟨x.hom.comp (cAntipodeAlgHom A)⟩
  mul_assoc x y z := CharMul.ext (convMul_assoc x.hom y.hom z.hom)
  one_mul x := CharMul.ext (convMul_one_left x.hom)
  mul_one x := CharMul.ext (convMul_one_right x.hom)
  inv_mul_cancel x := CharMul.ext (convMul_inv_left x.hom)
  mul_comm x y := CharMul.ext (convMul_comm x.hom y.hom)

/-- `CharMul A` is finite because distinct `ℂ`-algebra homs into `ℂ` are linearly independent. -/
instance (A : HCat) : Finite (CharMul A) := by
  have hfin : Finite (Carrier A →ₐ[ℂ] ℂ) :=
    (linearIndependent_algHom_toLinearMap ℂ (Carrier A) ℂ).finite
  exact Finite.of_injective CharMul.hom (fun _ _ h => CharMul.ext h)

/-- Additive character group `Additive (CharMul A)` as an object of `FinAbCat`. -/
noncomputable def charFinAb (A : HCat) : FinAbCat :=
  finAbOf (Additive (CharMul A))

/-- Contravariant map on character groups induced by `f : A ⟶ B` in `HCat`. -/
noncomputable def charMap {A B : HCat} (f : A ⟶ B) : charFinAb B ⟶ charFinAb A :=
  have := homBase_isComonHom f
  finAbHom (MonoidHom.toAdditive
    { toFun := fun χ => ⟨χ.hom.comp (homToAlgHom f)⟩
      map_one' := CharMul.ext (by
        ext x
        have h := congrArg (fun g : A.X ⟶ 𝟙_ FinVectC => g.hom.hom x.val)
          (IsComonHom.hom_counit (f := homBase f))
        exact h)
      map_mul' := fun χ ψ => CharMul.ext (by
        ext x
        change convMul χ.hom ψ.hom (homToAlgHom f x) =
          convMul (χ.hom.comp (homToAlgHom f)) (ψ.hom.comp (homToAlgHom f)) x
        rw [convMul_apply, convMul_apply]
        have hcom := congrArg (fun g : A.X ⟶ B.X ⊗ B.X => g.hom.hom x.val)
          (IsComonHom.hom_comul (f := homBase f))
        have hcom' : cComul B (homToAlgHom f x) =
            (TensorProduct.map (homToAlgHom f).toLinearMap (homToAlgHom f).toLinearMap)
              (cComul A x) := by
          have haux : ∀ t : A.X ⊗[ℂ] A.X,
              TensorProduct.map (toCarrier B).toLinearMap (toCarrier B).toLinearMap
                (TensorProduct.map (homBase f).hom.hom (homBase f).hom.hom t) =
              TensorProduct.map (homToAlgHom f).toLinearMap (homToAlgHom f).toLinearMap
                (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap t) := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero => simp
            | tmul a b => rfl
            | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
          change TensorProduct.map (toCarrier B).toLinearMap (toCarrier B).toLinearMap
            ((homBase f ≫ Δ[B.X]).hom.hom x.val) = _
          rw [hcom]
          exact haux ((Δ[A.X]).hom.hom x.val)
        rw [hcom']
        generalize cComul A x = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]) })

/-- The contravariant character-group functor `HCat ⥤ FinAbCatᵒᵖ`. -/
noncomputable def charFunctor : HCat ⥤ FinAbCatᵒᵖ where
  obj A := Opposite.op (charFinAb A)
  map f := (charMap f).op
  map_id A := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext χ
    apply Additive.toMul.injective
    exact CharMul.ext (by ext x; rfl)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext χ
    apply Additive.toMul.injective
    exact CharMul.ext (by ext x; rfl)

/-! ### Section 5: Function Hopf algebra functor `FinAbCatᵒᵖ ⥤ HCat` -/

/-- Function space `M → ℂ` as an object of `FinVectC` for `M : FinAbCat`. -/
abbrev funObj (M : FinAbCat) : FinVectC :=
  FGModuleCat.of ℂ (M.obj → ℂ)

/-- Kronecker delta `δ m : M → ℂ`. -/
noncomputable def delta {M : Type} [DecidableEq M] (m : M) : M → ℂ := Pi.single m 1

lemma fun_eq_sum_delta {M : Type} [Fintype M] [DecidableEq M] (f : M → ℂ) :
    f = ∑ m : M, f m • delta m := by
  ext k
  simp [delta, Finset.sum_apply, Pi.single_apply]

/-- Comultiplication on `M → ℂ`: `(Δ f)(x, y) = f (x + y)`. -/
noncomputable def funComulLM (M : FinAbCat) : (M.obj → ℂ) →ₗ[ℂ] (M.obj → ℂ) ⊗[ℂ] (M.obj → ℂ) :=
  let _ : Fintype M.obj := Fintype.ofFinite M.obj
  let _ : DecidableEq M.obj := Classical.decEq M.obj
  { toFun := fun f => ∑ x : M.obj, ∑ y : M.obj, f (x + y) • (delta x ⊗ₜ[ℂ] delta y)
    map_add' := fun f g => by
      simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r f => by
      simp [mul_smul, Finset.smul_sum] }

lemma funComulLM_eq_sum (K : FinAbCat) (h : K.obj → ℂ) :
    let _ : Fintype K.obj := Fintype.ofFinite K.obj
    let _ : DecidableEq K.obj := Classical.decEq K.obj
    funComulLM K h = ∑ x : K.obj, delta x ⊗ₜ[ℂ] (fun y => h (x + y)) := by
  let _ : Fintype K.obj := Fintype.ofFinite K.obj
  let _ : DecidableEq K.obj := Classical.decEq K.obj
  change (∑ x : K.obj, ∑ y : K.obj, h (x + y) • (delta x ⊗ₜ[ℂ] delta y)) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fun_eq_sum_delta (fun y => h (x + y)), TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun y _ => (TensorProduct.tmul_smul _ _ _).symm

/-- Pointwise multiplication on `M → ℂ` as a linear map `(M → ℂ) ⊗ (M → ℂ) →ₗ[ℂ] (M → ℂ)`. -/
noncomputable def funMulLM (M : FinAbCat) : (M.obj → ℂ) ⊗[ℂ] (M.obj → ℂ) →ₗ[ℂ] (M.obj → ℂ) :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun g => f * g
          map_add' := fun g1 g2 => mul_add f g1 g2
          map_smul' := fun r g => by ext m; simp [mul_left_comm] }
      map_add' := fun f1 f2 => by ext g m; simp [add_mul]
      map_smul' := fun r f => by ext g m; simp }

/-- Unit `ℂ →ₗ[ℂ] (M → ℂ)` sending `c` to the constant function `c`. -/
noncomputable def funOneLM (M : FinAbCat) : ℂ →ₗ[ℂ] (M.obj → ℂ) :=
  { toFun := fun c _ => c
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Counit `(M → ℂ) →ₗ[ℂ] ℂ` evaluating at `0`. -/
noncomputable def funCounitLM (M : FinAbCat) : (M.obj → ℂ) →ₗ[ℂ] ℂ :=
  { toFun := fun f => f 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Antipode `(M → ℂ) →ₗ[ℂ] (M → ℂ)` sending `f` to `m ↦ f (-m)`. -/
noncomputable def funAntipodeLM (M : FinAbCat) : (M.obj → ℂ) →ₗ[ℂ] (M.obj → ℂ) :=
  { toFun := fun f m => f (-m)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- `HopfObj` structure on `funObj M`. -/
noncomputable instance funHopfObj (M : FinAbCat) : HopfObj (funObj M) where
  one := FGModuleCat.ofHom (funOneLM M)
  mul := FGModuleCat.ofHom (funMulLM M)
  one_mul := by
    apply fg_hom_ext_tmul
    intro c f
    change funMulLM M (funOneLM M c ⊗ₜ[ℂ] f) = c • f
    funext m
    rfl
  mul_one := by
    apply fg_hom_ext_tmul
    intro f c
    change funMulLM M (f ⊗ₜ[ℂ] funOneLM M c) = c • f
    funext m
    exact mul_comm (f m) c
  mul_assoc := by
    apply fg_hom_ext_tmul
    intro t h
    induction t using TensorProduct.induction_on with
    | zero => simp [TensorProduct.zero_tmul]
    | tmul f g =>
      change funMulLM M (funMulLM M (f ⊗ₜ[ℂ] g) ⊗ₜ[ℂ] h) =
        funMulLM M (f ⊗ₜ[ℂ] funMulLM M (g ⊗ₜ[ℂ] h))
      funext m
      exact mul_assoc (f m) (g m) (h m)
    | add u v ihu ihv =>
      simp only [TensorProduct.add_tmul, map_add]
      rw [ihu, ihv]
  counit := FGModuleCat.ofHom (funCounitLM M)
  comul := FGModuleCat.ofHom (funComulLM M)
  counit_comul := by
    let _ : Fintype M.obj := Fintype.ofFinite M.obj
    let _ : DecidableEq M.obj := Classical.decEq M.obj
    apply fg_hom_ext_apply
    intro f
    change (LinearMap.rTensor (M.obj → ℂ) (funCounitLM M)) (funComulLM M f) =
      (1 : ℂ) ⊗ₜ[ℂ] f
    have h1 : (LinearMap.rTensor (M.obj → ℂ) (funCounitLM M)) (funComulLM M f) =
        ∑ x : M.obj, ∑ y : M.obj, f (x + y) • (delta x 0 ⊗ₜ[ℂ] delta y) := by
      simp [funComulLM, funCounitLM]
    rw [h1]
    have hsum : (∑ x : M.obj, ∑ y : M.obj, f (x + y) • (delta x 0 ⊗ₜ[ℂ] delta y)) =
        ∑ y : M.obj, f y • ((1 : ℂ) ⊗ₜ[ℂ] delta y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ∀ x : M.obj,
          f (x + y) • (delta x 0 ⊗ₜ[ℂ] delta y) =
          if x = 0 then f y • ((1 : ℂ) ⊗ₜ[ℂ] delta y) else 0 := by
        intro x
        by_cases hx : x = 0
        · subst hx; simp [delta]
        · simp [delta, hx, eq_comm]
      simp_rw [this]
      simp
    rw [hsum]
    have h2 : ∑ y : M.obj, f y • ((1 : ℂ) ⊗ₜ[ℂ] delta y) =
        (1 : ℂ) ⊗ₜ[ℂ] (∑ y : M.obj, f y • delta y) := by
      simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    rw [h2, ← fun_eq_sum_delta f]
  comul_counit := by
    let _ : Fintype M.obj := Fintype.ofFinite M.obj
    let _ : DecidableEq M.obj := Classical.decEq M.obj
    apply fg_hom_ext_apply
    intro f
    change (LinearMap.lTensor (M.obj → ℂ) (funCounitLM M)) (funComulLM M f) =
      f ⊗ₜ[ℂ] (1 : ℂ)
    have h1 : (LinearMap.lTensor (M.obj → ℂ) (funCounitLM M)) (funComulLM M f) =
        ∑ x : M.obj, ∑ y : M.obj, f (x + y) • (delta x ⊗ₜ[ℂ] delta y 0) := by
      simp [funComulLM, funCounitLM]
    rw [h1]
    have hsum : (∑ x : M.obj, ∑ y : M.obj, f (x + y) • (delta x ⊗ₜ[ℂ] delta y 0)) =
        ∑ x : M.obj, f x • (delta x ⊗ₜ[ℂ] (1 : ℂ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have : ∀ y : M.obj,
          f (x + y) • (delta x ⊗ₜ[ℂ] delta y 0) =
          if y = 0 then f x • (delta x ⊗ₜ[ℂ] (1 : ℂ)) else 0 := by
        intro y
        by_cases hy : y = 0
        · subst hy; simp [delta]
        · simp [delta, hy, eq_comm]
      simp_rw [this]
      simp
    rw [hsum]
    have h2 : ∑ x : M.obj, f x • (delta x ⊗ₜ[ℂ] (1 : ℂ)) =
        (∑ x : M.obj, f x • delta x) ⊗ₜ[ℂ] (1 : ℂ) := by
      simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    rw [h2, ← fun_eq_sum_delta f]
  comul_assoc := by
    let _ : Fintype M.obj := Fintype.ofFinite M.obj
    let _ : DecidableEq M.obj := Classical.decEq M.obj
    apply fg_hom_ext_apply
    intro f
    change (LinearMap.lTensor (M.obj → ℂ) (funComulLM M)) (funComulLM M f) =
      (TensorProduct.assoc ℂ (M.obj → ℂ) (M.obj → ℂ) (M.obj → ℂ))
        ((LinearMap.rTensor (M.obj → ℂ) (funComulLM M)) (funComulLM M f))
    have hL : (LinearMap.lTensor (M.obj → ℂ) (funComulLM M)) (funComulLM M f) =
        ∑ a : M.obj, ∑ b : M.obj, ∑ c : M.obj,
          f (a + b + c) • (delta a ⊗ₜ[ℂ] (delta b ⊗ₜ[ℂ] delta c)) := by
      simp only [funComulLM, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        LinearMap.lTensor_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      trans (∑ b : M.obj, ∑ c : M.obj, ∑ y : M.obj,
        (f (a + y) * delta y (b + c)) • (delta a ⊗ₜ[ℂ] (delta b ⊗ₜ[ℂ] delta c)))
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        have hstep : ∀ y : M.obj,
            (f (a + y) * delta y (b + c)) • (delta a ⊗ₜ[ℂ] (delta b ⊗ₜ[ℂ] delta c)) =
            if y = b + c then
              f (a + b + c) • (delta a ⊗ₜ[ℂ] (delta b ⊗ₜ[ℂ] delta c))
            else 0 := by
          intro y
          by_cases hy : y = b + c
          · subst hy; simp [delta, add_assoc]
          · simp [delta, hy, eq_comm]
        simp_rw [hstep]
        simp
    have hR : (TensorProduct.assoc ℂ (M.obj → ℂ) (M.obj → ℂ) (M.obj → ℂ))
        ((LinearMap.rTensor (M.obj → ℂ) (funComulLM M)) (funComulLM M f)) =
        ∑ a : M.obj, ∑ b : M.obj, ∑ c : M.obj,
          f (a + b + c) • (delta a ⊗ₜ[ℂ] (delta b ⊗ₜ[ℂ] delta c)) := by
      simp only [funComulLM, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        LinearMap.rTensor_tmul, TensorProduct.sum_tmul, TensorProduct.smul_tmul',
        TensorProduct.assoc_tmul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      trans (∑ c : M.obj, ∑ a : M.obj, ∑ b : M.obj, ∑ x : M.obj,
        (f (x + c) * delta x (a + b)) • (delta a ⊗ₜ[ℂ] (delta b ⊗ₜ[ℂ] delta c)))
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · trans (∑ c : M.obj, ∑ a : M.obj, ∑ b : M.obj,
          f (a + b + c) • (delta a ⊗ₜ[ℂ] (delta b ⊗ₜ[ℂ] delta c)))
        · refine Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hstep : ∀ x : M.obj,
              (f (x + c) * delta x (a + b)) • (delta a ⊗ₜ[ℂ] (delta b ⊗ₜ[ℂ] delta c)) =
              if x = a + b then
                f (a + b + c) • (delta a ⊗ₜ[ℂ] (delta b ⊗ₜ[ℂ] delta c))
              else 0 := by
            intro x
            by_cases hx : x = a + b
            · subst hx; simp [delta]
            · simp [delta, hx, eq_comm]
          simp_rw [hstep]
          simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hL, hR]
  mul_comul := by
    let _ : Fintype M.obj := Fintype.ofFinite M.obj
    let _ : DecidableEq M.obj := Classical.decEq M.obj
    apply fg_hom_ext_tmul
    intro f g
    change funComulLM M (f * g) =
      (((tensorμ (funObj M) (funObj M) (funObj M) (funObj M) ≫
        (FGModuleCat.ofHom (funMulLM M) ⊗ₘ FGModuleCat.ofHom (funMulLM M))) :
        ((funObj M ⊗ funObj M : FinVectC) ⊗ (funObj M ⊗ funObj M : FinVectC) : FinVectC) ⟶
          (funObj M ⊗ funObj M : FinVectC)).hom.hom
        ((funComulLM M f) ⊗ₜ[ℂ] (funComulLM M g)))
    have hmul : ∀ (u1 u2 v1 v2 : M.obj → ℂ),
        (((tensorμ (funObj M) (funObj M) (funObj M) (funObj M) ≫
          (FGModuleCat.ofHom (funMulLM M) ⊗ₘ FGModuleCat.ofHom (funMulLM M))) :
          ((funObj M ⊗ funObj M : FinVectC) ⊗ (funObj M ⊗ funObj M : FinVectC) : FinVectC) ⟶
            (funObj M ⊗ funObj M : FinVectC)).hom.hom
          ((u1 ⊗ₜ[ℂ] u2) ⊗ₜ[ℂ] (v1 ⊗ₜ[ℂ] v2))) =
        (u1 * v1) ⊗ₜ[ℂ] (u2 * v2) := fun u1 u2 v1 v2 => by
      rw [fg_comp_apply, fg_tensorμ_apply, fg_tensorHom_apply]
      rfl
    rw [funComulLM_eq_sum M (f * g), funComulLM_eq_sum M f, funComulLM_eq_sum M g]
    have hdd : ∀ (a b : M.obj), delta a * delta b = if a = b then delta a else 0 := by
      intro a b
      funext k
      by_cases h : a = b
      · subst h; simp [delta, Pi.single_apply]
      · simp only [Pi.mul_apply, delta, Pi.single_apply, if_neg h, Pi.zero_apply]
        by_cases hkb : k = b
        · subst hkb; simp [Ne.symm h]
        · simp [hkb]
    rw [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [TensorProduct.tmul_sum, map_sum]
    symm
    rw [Finset.sum_eq_single x]
    · rw [hmul, hdd, if_pos rfl]
      rfl
    · intro x' _ hx'
      rw [hmul, hdd, if_neg (Ne.symm hx'), TensorProduct.zero_tmul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  one_comul := by
    let _ : Fintype M.obj := Fintype.ofFinite M.obj
    let _ : DecidableEq M.obj := Classical.decEq M.obj
    apply fg_hom_ext_apply
    intro (c : ℂ)
    have hR : (((λ_ (𝟙_ FinVectC)).inv ≫
        (FGModuleCat.ofHom (funOneLM M) ⊗ₘ FGModuleCat.ofHom (funOneLM M))) :
        𝟙_ FinVectC ⟶ (funObj M ⊗ funObj M : FinVectC)).hom.hom c =
        (funOneLM M (1 : ℂ)) ⊗ₜ[ℂ] (funOneLM M c) := by
      rw [fg_comp_apply, fg_lid_inv_eq]
      change (FGModuleCat.ofHom (funOneLM M) ⊗ₘ FGModuleCat.ofHom (funOneLM M)).hom.hom
        ((1 : ℂ) ⊗ₜ[ℂ] c) = _
      rw [fg_tensorHom_apply]
      rfl
    change funComulLM M (fun _ => c) =
      (((λ_ (𝟙_ FinVectC)).inv ≫
        (FGModuleCat.ofHom (funOneLM M) ⊗ₘ FGModuleCat.ofHom (funOneLM M))) :
        𝟙_ FinVectC ⟶ (funObj M ⊗ funObj M : FinVectC)).hom.hom c
    rw [hR, funComulLM_eq_sum M]
    have h1 : (fun _ : M.obj => (1 : ℂ)) = ∑ x : M.obj, delta x := by
      simpa using fun_eq_sum_delta (fun _ : M.obj => (1 : ℂ))
    change (∑ x : M.obj, delta x ⊗ₜ[ℂ] (fun _ => c)) =
      (fun _ : M.obj => (1 : ℂ)) ⊗ₜ[ℂ] (fun _ : M.obj => c)
    rw [h1, TensorProduct.sum_tmul]
  mul_counit := by
    apply fg_hom_ext_tmul
    intro f g
    change (f * g) 0 = f 0 * g 0
    rfl
  one_counit := by
    apply fg_hom_ext_apply
    intro c
    rfl
  antipode := FGModuleCat.ofHom (funAntipodeLM M)
  antipode_left := by
    let _ : Fintype M.obj := Fintype.ofFinite M.obj
    let _ : DecidableEq M.obj := Classical.decEq M.obj
    apply fg_hom_ext_apply
    intro f
    funext m
    change (funMulLM M ((LinearMap.rTensor (M.obj → ℂ) (funAntipodeLM M))
      (funComulLM M f))) m = f 0
    simp only [funComulLM, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      LinearMap.rTensor_tmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ (x y : M.obj),
        f (x + y) * (funMulLM M (funAntipodeLM M (delta x) ⊗ₜ[ℂ] delta y)) m =
        if x = -m then (if y = m then f 0 else 0) else 0 := by
      intro x y
      change f (x + y) * (delta x (-m) * delta y m) = _
      by_cases hx : x = -m
      · subst hx
        by_cases hy : y = m
        · subst hy; simp [delta]
        · simp [delta, hy]
      · simp [delta, hx, eq_comm]
    simp_rw [hterm]
    simp
  antipode_right := by
    let _ : Fintype M.obj := Fintype.ofFinite M.obj
    let _ : DecidableEq M.obj := Classical.decEq M.obj
    apply fg_hom_ext_apply
    intro f
    funext m
    change (funMulLM M ((LinearMap.lTensor (M.obj → ℂ) (funAntipodeLM M))
      (funComulLM M f))) m = f 0
    simp only [funComulLM, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      LinearMap.lTensor_tmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ (x y : M.obj),
        f (x + y) * (funMulLM M (delta x ⊗ₜ[ℂ] funAntipodeLM M (delta y))) m =
        if x = m then (if y = -m then f 0 else 0) else 0 := by
      intro x y
      change f (x + y) * (delta x m * delta y (-m)) = _
      by_cases hx : x = m
      · rw [hx]
        by_cases hy : y = -m
        · rw [hy]; simp [delta]
        · simp [delta, hy]
      · simp [delta, hx]
    simp_rw [hterm]
    simp

noncomputable instance funIsCommMonObj (M : FinAbCat) : IsCommMonObj (funObj M) where
  mul_comm := by
    apply fg_hom_ext_tmul
    intro f g
    change funMulLM M (g ⊗ₜ[ℂ] f) = funMulLM M (f ⊗ₜ[ℂ] g)
    funext m
    exact mul_comm (g m) (f m)

noncomputable instance funIsCommComonObj (M : FinAbCat) : IsCommComonObj (funObj M) where
  comul_comm := by
    let _ : Fintype M.obj := Fintype.ofFinite M.obj
    let _ : DecidableEq M.obj := Classical.decEq M.obj
    apply fg_hom_ext_apply
    intro f
    change (TensorProduct.comm ℂ (M.obj → ℂ) (M.obj → ℂ)) (funComulLM M f) = funComulLM M f
    simp only [funComulLM, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      TensorProduct.comm_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [add_comm]

/-- Function Hopf algebra object in `HCat` associated to `M : FinAbCat`. -/
noncomputable abbrev funHopf (M : FinAbCat) : HCat := ⟨funObj M⟩

/-- Pullback morphism `funObj N ⟶ funObj M` for `φ : M ⟶ N` in `FinAbCat`. -/
noncomputable def funPullbackLM {M N : FinAbCat} (φ : M ⟶ N) : (N.obj → ℂ) →ₗ[ℂ] (M.obj → ℂ) :=
  { toFun := fun f m => f (φ.hom.hom m)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Construct an `HCat` morphism from a `FinVectC` morphism satisfying `IsBimonHom`. -/
noncomputable def mkHCatHom {A B : HCat} (f : A.X ⟶ B.X) [IsBimonHom f] : A ⟶ B :=
  let fm : A.toHopf.toBimon.X ⟶ B.toHopf.toBimon.X :=
    Mon.Hom.mk' f (IsMonHom.one_hom (f := f)) (IsMonHom.mul_hom (f := f))
  InducedCategory.homMk (InducedCategory.homMk
    (Comon.Hom.mk' (M := A.toHopf.toBimon) (N := B.toHopf.toBimon) fm
      (Mon.Hom.ext (IsComonHom.hom_counit (f := f)))
      (Mon.Hom.ext (IsComonHom.hom_comul (f := f)))))

lemma mkHCatHom_base {A B : HCat} (f : A.X ⟶ B.X) [IsBimonHom f] :
    homBase (mkHCatHom f) = f := rfl

lemma hcat_hom_ext {A B : HCat} {f g : A ⟶ B} (h : homBase f = homBase g) : f = g :=
  InducedCategory.hom_ext (InducedCategory.hom_ext (Bimon.ext h))

lemma funPullback_isBimonHom {M N : FinAbCat} (φ : M ⟶ N) :
    IsBimonHom (FGModuleCat.ofHom (funPullbackLM φ) : funObj N ⟶ funObj M) := by
  let _ : Fintype M.obj := Fintype.ofFinite M.obj
  let _ : DecidableEq M.obj := Classical.decEq M.obj
  let _ : Fintype N.obj := Fintype.ofFinite N.obj
  let _ : DecidableEq N.obj := Classical.decEq N.obj
  refine
    { one_hom := by
        apply fg_hom_ext_apply; intro c; rfl
      mul_hom := by
        apply fg_hom_ext_tmul; intro f g; rfl
      hom_counit := by
        apply fg_hom_ext_apply; intro f
        change f (φ.hom.hom 0) = f 0
        rw [map_zero]
      hom_comul := by
        apply fg_hom_ext_apply; intro f
        change funComulLM M (funPullbackLM φ f) =
          TensorProduct.map (funPullbackLM φ) (funPullbackLM φ) (funComulLM N f)
        rw [funComulLM_eq_sum M, funComulLM_eq_sum N, map_sum]
        symm
        calc
          ∑ x : N.obj, TensorProduct.map (funPullbackLM φ) (funPullbackLM φ)
              (delta x ⊗ₜ[ℂ] (fun y => f (x + y)))
            = ∑ x : N.obj,
                (∑ a : M.obj, delta x (φ.hom.hom a) • delta a) ⊗ₜ[ℂ]
                  (fun b => f (x + φ.hom.hom b)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [TensorProduct.map_tmul, fun_eq_sum_delta (funPullbackLM φ (delta x))]
              rfl
          _ = ∑ x : N.obj, ∑ a : M.obj,
                delta a ⊗ₜ[ℂ] (delta x (φ.hom.hom a) • (fun b => f (x + φ.hom.hom b))) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [TensorProduct.sum_tmul]
              refine Finset.sum_congr rfl fun a _ => TensorProduct.smul_tmul _ _ _
          _ = ∑ a : M.obj, delta a ⊗ₜ[ℂ]
                (∑ x : N.obj, delta x (φ.hom.hom a) • (fun b => f (x + φ.hom.hom b))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => (TensorProduct.tmul_sum _ _ _).symm
          _ = ∑ a : M.obj, delta a ⊗ₜ[ℂ] (fun b => funPullbackLM φ f (a + b)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              congr 1
              funext b
              rw [Finset.sum_apply, Finset.sum_eq_single (φ.hom.hom a)]
              · simp [delta, funPullbackLM, map_add]
              · intro x _ hx
                have : delta x (φ.hom.hom a) = 0 := by simp [delta, Ne.symm hx]
                simp [this]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim }

/-- Contravariant function Hopf algebra functor `FinAbCatᵒᵖ ⥤ HCat`. -/
noncomputable def funFunctor : FinAbCatᵒᵖ ⥤ HCat where
  obj M := funHopf M.unop
  map φ :=
    @mkHCatHom (funHopf _) (funHopf _) (FGModuleCat.ofHom (funPullbackLM φ.unop))
      (funPullback_isBimonHom φ.unop)
  map_id _ := hcat_hom_ext (fg_hom_ext_apply fun _ => rfl)
  map_comp _ _ := hcat_hom_ext (fg_hom_ext_apply fun _ => rfl)

/-! ### Section 6: Cartier's theorem and bijectivity of evaluation `Carrier A → (CharMul A → ℂ)` -/

/-- Augmentation ideal `ker (cCounitAlgHom A)` of `Carrier A`. -/
noncomputable def augIdeal (A : HCat) : Ideal (Carrier A) :=
  RingHom.ker (cCounitAlgHom A).toRingHom

lemma mem_augIdeal_iff {A : HCat} (x : Carrier A) : x ∈ augIdeal A ↔ cCounit A x = 0 := Iff.rfl

lemma augIdeal_pow_stabilizes (A : HCat) :
    ∃ N : ℕ, 1 ≤ N ∧ augIdeal A ^ N = augIdeal A ^ (N + 1) := by
  let d : ℕ → ℕ := fun n => Module.finrank ℂ ((augIdeal A ^ (n + 1)).restrictScalars ℂ)
  let _ : DecidablePred (fun k : ℕ => ∃ n : ℕ, d n = k) := Classical.decPred _
  have hex : ∃ k : ℕ, ∃ n : ℕ, d n = k := ⟨d 0, 0, rfl⟩
  let k0 : ℕ := Nat.find hex
  obtain ⟨n0, hn0⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, k0 ≤ d m := fun m => Nat.find_min' hex ⟨m, rfl⟩
  have hle : (augIdeal A ^ (n0 + 2)).restrictScalars ℂ ≤
      (augIdeal A ^ (n0 + 1)).restrictScalars ℂ :=
    Ideal.pow_le_pow_right (Nat.le_succ _)
  have hfin_le : d (n0 + 1) ≤ d n0 := Submodule.finrank_mono hle
  have hfin_eq : d (n0 + 1) = d n0 := le_antisymm hfin_le (hn0 ▸ hmin (n0 + 1))
  have heq : (augIdeal A ^ (n0 + 2)).restrictScalars ℂ =
      (augIdeal A ^ (n0 + 1)).restrictScalars ℂ :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  refine ⟨n0 + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  ext x
  exact SetLike.ext_iff.mp heq.symm x

lemma ideal_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono (ideal_pow_mono h n) h

lemma ideal_pow_eq_of_succ {R : Type*} [CommRing R] (I : Ideal R) {N : ℕ}
    (h : I ^ N = I ^ (N + 1)) : ∀ k : ℕ, I ^ (N + k) = I ^ N
  | 0 => rfl
  | k + 1 => by
    calc
      I ^ (N + (k + 1)) = I ^ (N + k) * I := by rw [← add_assoc, pow_succ]
      _ = I ^ N * I := by rw [ideal_pow_eq_of_succ I h k]
      _ = I ^ (N + 1) := (pow_succ _ _).symm
      _ = I ^ N := h.symm

lemma ideal_sup_pow_eq_bot {R : Type*} [CommRing R] {I J : Ideal R} {N : ℕ}
    (hI : I ^ N = ⊥) (hJ : J ^ N = ⊥) : (I ⊔ J) ^ (2 * N) = ⊥ := by
  rw [eq_bot_iff]
  have hle : (I ⊔ J) ^ (2 * N) ≤ I ^ N ⊔ J ^ N := by
    have : ∀ (a b : ℕ), (I ⊔ J) ^ (a + b) ≤ I ^ a ⊔ J ^ b := by
      intro a
      induction a with
      | zero => intro b; simp
      | succ a iha =>
        intro b
        induction b with
        | zero => simp
        | succ b ihb =>
          have h1 : (I ⊔ J) ^ (a + 1 + (b + 1)) = (I ⊔ J) ^ (a + (b + 1)) * (I ⊔ J) := by
            rw [show a + 1 + (b + 1) = a + (b + 1) + 1 by omega, pow_succ]
          rw [h1, Ideal.mul_sup]
          refine sup_le ?_ ?_
          · calc
              (I ⊔ J) ^ (a + (b + 1)) * I ≤ (I ^ a ⊔ J ^ (b + 1)) * I :=
                Ideal.mul_mono_left (iha (b + 1))
              _ = I ^ a * I ⊔ J ^ (b + 1) * I := Ideal.sup_mul _ _ _
              _ ≤ I ^ (a + 1) ⊔ J ^ (b + 1) := by
                rw [pow_succ]
                exact sup_le_sup_left Ideal.mul_le_left _
          · calc
              (I ⊔ J) ^ (a + (b + 1)) * J = (I ⊔ J) ^ (a + 1 + b) * J := by
                rw [show a + (b + 1) = a + 1 + b by omega]
              _ ≤ (I ^ (a + 1) ⊔ J ^ b) * J := Ideal.mul_mono_left ihb
              _ = I ^ (a + 1) * J ⊔ J ^ b * J := Ideal.sup_mul _ _ _
              _ ≤ I ^ (a + 1) ⊔ J ^ (b + 1) := by
                rw [pow_succ]
                exact sup_le_sup_right Ideal.mul_le_left _
    simpa [two_mul] using this N N
  rw [hI, hJ, sup_bot_eq] at hle
  exact hle

/-- Cartier's theorem in characteristic `0`: for every `A : HCat`, the augmentation ideal is
idempotent (`augIdeal A = augIdeal A ^ 2`). -/
lemma augIdeal_eq_sq (A : HCat) : augIdeal A = augIdeal A ^ 2 := by
  obtain ⟨N, hN1, hstab⟩ := augIdeal_pow_stabilizes A
  let I := augIdeal A
  let J := I ^ N
  have h2N : I ^ (2 * N) = J := by
    have := ideal_pow_eq_of_succ I hstab N
    simpa [two_mul, J] using this
  let Q := Carrier A ⧸ J
  let π : Carrier A →ₐ[ℂ] Q := Ideal.Quotient.mkₐ ℂ J
  have hJleI : J ≤ I := by
    calc
      J = I ^ N := rfl
      _ ≤ I ^ 1 := Ideal.pow_le_pow_right hN1
      _ = I := pow_one I
  let εQ : Q →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ J (cCounitAlgHom A) (fun a ha => hJleI ha)
  let mQ : Ideal Q := Ideal.map π.toRingHom I
  have hmQ_eq : mQ = RingHom.ker εQ.toRingHom := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change cCounit A x = 0
      exact hx
    · intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hx : x ∈ I := hq
      exact Ideal.mem_map_of_mem π.toRingHom hx
  have hmQ_pow : mQ ^ N = ⊥ := by
    rw [← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    change π x = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
  let φ : Carrier A →ₐ[ℂ] Q ⊗[ℂ] Q :=
    (Algebra.TensorProduct.map π π).comp (cComulAlgHom A)
  have hφ_ker : ∀ a ∈ J, φ a = 0 := by
    let M1 : Ideal (Q ⊗[ℂ] Q) := Ideal.map Algebra.TensorProduct.includeLeftRingHom mQ
    let M2 : Ideal (Q ⊗[ℂ] Q) :=
      Ideal.map (Algebra.TensorProduct.includeRight (R := ℂ) (A := Q) (B := Q)).toRingHom mQ
    have hM1 : M1 ^ N = ⊥ := by rw [← Ideal.map_pow, hmQ_pow, Ideal.map_bot]
    have hM2 : M2 ^ N = ⊥ := by rw [← Ideal.map_pow, hmQ_pow, Ideal.map_bot]
    have hsup2N : (M1 ⊔ M2) ^ (2 * N) = ⊥ := ideal_sup_pow_eq_bot hM1 hM2
    have hmem : ∀ x ∈ I, φ x ∈ M1 ⊔ M2 := by
      intro x hx
      have hε : (Algebra.TensorProduct.lmul' ℂ)
          ((Algebra.TensorProduct.map εQ εQ) (φ x)) = 0 := by
        have hcomp : ((Algebra.TensorProduct.lmul' ℂ).comp
            ((Algebra.TensorProduct.map εQ εQ).comp φ)) =
            convMul (cCounitAlgHom A) (cCounitAlgHom A) := by
          ext y
          change (Algebra.TensorProduct.lmul' ℂ)
            ((Algebra.TensorProduct.map εQ εQ) ((Algebra.TensorProduct.map π π) (cComul A y))) =
            (Algebra.TensorProduct.lmul' ℂ)
              ((Algebra.TensorProduct.map (cCounitAlgHom A) (cCounitAlgHom A)) (cComul A y))
          generalize cComul A y = t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => rfl
          | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
        have := congrArg (fun f : Carrier A →ₐ[ℂ] ℂ => f x) hcomp
        rw [convMul_one_left] at this
        have hx0 : cCounitAlgHom A x = 0 := (mem_augIdeal_iff x).mp hx
        simpa [hx0] using this
      have hgen : ∀ t : Q ⊗[ℂ] Q,
          (Algebra.TensorProduct.lmul' ℂ) ((Algebra.TensorProduct.map εQ εQ) t) = 0 →
          t ∈ M1 ⊔ M2 := by
        intro t ht
        have hdecomp : ∀ u : Q ⊗[ℂ] Q,
            u - ((Algebra.TensorProduct.lmul' ℂ)
              ((Algebra.TensorProduct.map εQ εQ) u)) • ((1 : Q) ⊗ₜ[ℂ] (1 : Q)) ∈ M1 ⊔ M2 := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            have ha : a - εQ a • (1 : Q) ∈ mQ := by
              rw [hmQ_eq]; change εQ (a - εQ a • 1) = 0; simp
            have hb : b - εQ b • (1 : Q) ∈ mQ := by
              rw [hmQ_eq]; change εQ (b - εQ b • 1) = 0; simp
            have h1 : (a - εQ a • (1 : Q)) ⊗ₜ[ℂ] b ∈ M1 := by
              have hmul : (a - εQ a • (1 : Q)) ⊗ₜ[ℂ] b =
                  ((1 : Q) ⊗ₜ[ℂ] b) * ((a - εQ a • (1 : Q)) ⊗ₜ[ℂ] (1 : Q)) := by
                simp [Algebra.TensorProduct.tmul_mul_tmul]
              rw [hmul]
              exact Ideal.mul_mem_left M1 _ (Ideal.mem_map_of_mem _ ha)
            have h2 : (εQ a • (1 : Q)) ⊗ₜ[ℂ] (b - εQ b • (1 : Q)) ∈ M2 := by
              have hmul : (εQ a • (1 : Q)) ⊗ₜ[ℂ] (b - εQ b • (1 : Q)) =
                  ((εQ a • (1 : Q)) ⊗ₜ[ℂ] (1 : Q)) * ((1 : Q) ⊗ₜ[ℂ] (b - εQ b • (1 : Q))) := by
                simp [Algebra.TensorProduct.tmul_mul_tmul]
              rw [hmul]
              exact Ideal.mul_mem_left M2 _ (Ideal.mem_map_of_mem _ hb)
            have heq : a ⊗ₜ[ℂ] b -
                ((Algebra.TensorProduct.lmul' ℂ)
                  ((Algebra.TensorProduct.map εQ εQ) (a ⊗ₜ[ℂ] b))) • ((1 : Q) ⊗ₜ[ℂ] (1 : Q)) =
                (a - εQ a • (1 : Q)) ⊗ₜ[ℂ] b +
                  (εQ a • (1 : Q)) ⊗ₜ[ℂ] (b - εQ b • (1 : Q)) := by
              change a ⊗ₜ[ℂ] b - (εQ a * εQ b) • ((1 : Q) ⊗ₜ[ℂ] (1 : Q)) = _
              rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul',
                ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
              abel
            rw [heq]
            exact Submodule.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
          | add u1 u2 ih1 ih2 =>
            have heq : u1 + u2 - ((Algebra.TensorProduct.lmul' ℂ)
                ((Algebra.TensorProduct.map εQ εQ) (u1 + u2))) • ((1 : Q) ⊗ₜ[ℂ] (1 : Q)) =
                (u1 - ((Algebra.TensorProduct.lmul' ℂ)
                  ((Algebra.TensorProduct.map εQ εQ) u1)) • ((1 : Q) ⊗ₜ[ℂ] (1 : Q))) +
                (u2 - ((Algebra.TensorProduct.lmul' ℂ)
                  ((Algebra.TensorProduct.map εQ εQ) u2)) • ((1 : Q) ⊗ₜ[ℂ] (1 : Q))) := by
              simp [map_add, add_smul]
              abel
            rw [heq]
            exact Submodule.add_mem _ ih1 ih2
        have := hdecomp t
        simpa [ht] using this
      exact hgen (φ x) hε
    have hI2N : Ideal.map φ.toRingHom (I ^ (2 * N)) ≤ (M1 ⊔ M2) ^ (2 * N) := by
      rw [Ideal.map_pow]
      exact ideal_pow_mono (Ideal.map_le_iff_le_comap.mpr hmem) (2 * N)
    rw [h2N, hsup2N, le_bot_iff] at hI2N
    intro a ha
    have : φ a ∈ (⊥ : Ideal (Q ⊗[ℂ] Q)) := by
      rw [← hI2N]; exact Ideal.mem_map_of_mem φ.toRingHom ha
    exact Ideal.mem_bot.mp this
  let ΔQ : Q →ₐ[ℂ] Q ⊗[ℂ] Q := Ideal.Quotient.liftₐ J φ hφ_ker
  have hΔQ_right : ∀ q : Q,
      (TensorProduct.rid ℂ Q).toLinearMap ((LinearMap.lTensor Q εQ.toLinearMap) (ΔQ q)) = q := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (TensorProduct.rid ℂ Q).toLinearMap
      ((LinearMap.lTensor Q εQ.toLinearMap) ((Algebra.TensorProduct.map π π) (cComul A x))) = π x
    have haux : ∀ t : Carrier A ⊗[ℂ] Carrier A,
        (TensorProduct.rid ℂ Q).toLinearMap
          ((LinearMap.lTensor Q εQ.toLinearMap) ((Algebra.TensorProduct.map π π) t)) =
        π ((TensorProduct.rid ℂ (Carrier A)).toLinearMap
          ((LinearMap.lTensor (Carrier A) (cCounit A)) t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change εQ (π b) • π a = π (cCounit A b • a)
        rw [map_smul]; rfl
      | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
    rw [haux, cComul_counit_right]
  have hΔQ_left : ∀ q : Q,
      (TensorProduct.lid ℂ Q).toLinearMap ((LinearMap.rTensor Q εQ.toLinearMap) (ΔQ q)) = q := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (TensorProduct.lid ℂ Q).toLinearMap
      ((LinearMap.rTensor Q εQ.toLinearMap) ((Algebra.TensorProduct.map π π) (cComul A x))) = π x
    have haux : ∀ t : Carrier A ⊗[ℂ] Carrier A,
        (TensorProduct.lid ℂ Q).toLinearMap
          ((LinearMap.rTensor Q εQ.toLinearMap) ((Algebra.TensorProduct.map π π) t)) =
        π ((TensorProduct.lid ℂ (Carrier A)).toLinearMap
          ((LinearMap.rTensor (Carrier A) (cCounit A)) t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change εQ (π a) • π b = π (cCounit A a • b)
        rw [map_smul]; rfl
      | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
    rw [haux, cComul_counit_left]
  have hmQ_zero : mQ = ⊥ := by
    by_contra hne
    have hlt : mQ ^ 2 < mQ := by
      refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) ?_
      intro heq
      have hpow : ∀ k : ℕ, 1 ≤ k → mQ ^ k = mQ := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => exact pow_one mQ
          | succ k => rw [pow_succ, ih (by omega), ← pow_two, heq]
      exact hne ((hpow N hN1).symm.trans hmQ_pow)
    obtain ⟨x, hx_m, hx_not⟩ := SetLike.exists_of_lt hlt
    let W : Submodule ℂ Q := (Submodule.span ℂ {(1 : Q)}) ⊔ (mQ ^ 2).restrictScalars ℂ
    have hxW : x ∉ W := by
      intro hmem
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨u, hu, v, hv, rfl⟩
      rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      have hv_m : v ∈ mQ := Ideal.pow_le_self (n := 2) (by norm_num) hv
      have hc : c = 0 := by
        have h1 : εQ (c • (1 : Q) + v) = 0 := by rw [hmQ_eq] at hx_m; exact hx_m
        have hv0 : εQ v = 0 := by rw [hmQ_eq] at hv_m; exact hv_m
        simpa [hv0] using h1
      subst hc
      simp only [zero_smul, zero_add] at hx_not
      exact hx_not hv
    obtain ⟨D, hDW, hDx⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℂ] ℂ) hxW (1 : ℂ)
    have hD_zero_of_mem : ∀ w ∈ W, D w = 0 := fun w hw => by
      have := congrArg (fun f : W →ₗ[ℂ] ℂ => f ⟨w, hw⟩) hDW
      exact this
    have hD1 : D 1 = 0 :=
      hD_zero_of_mem 1 (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
    have hDm2 : ∀ y ∈ mQ ^ 2, D y = 0 := fun y hy =>
      hD_zero_of_mem y (Submodule.mem_sup_right hy)
    have hD_leib : ∀ a b : Q, D (a * b) = D a * εQ b + εQ a * D b := by
      intro a b
      let a' : Q := a - εQ a • (1 : Q)
      let b' : Q := b - εQ b • (1 : Q)
      have ha' : a' ∈ mQ := by rw [hmQ_eq]; change εQ (a - εQ a • 1) = 0; simp
      have hb' : b' ∈ mQ := by rw [hmQ_eq]; change εQ (b - εQ b • 1) = 0; simp
      have hab' : a' * b' ∈ mQ ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mem_mul ha' hb'
      have hDa' : D a' = D a := by simp [a', hD1]
      have hDb' : D b' = D b := by simp [b', hD1]
      have hexp : a * b = a' * b' + εQ b • a' + εQ a • b' + (εQ a * εQ b) • (1 : Q) := by
        simp only [a', b', sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_sub, smul_smul, mul_comm (εQ b) (εQ a)]
        abel
      rw [hexp, map_add, map_add, map_add, hDm2 _ hab', map_smul, map_smul, map_smul, hD1,
        hDa', hDb']
      simp [mul_comm]
    let der : Q →ₗ[ℂ] Q :=
      (TensorProduct.rid ℂ Q).toLinearMap.comp ((LinearMap.lTensor Q D).comp ΔQ.toLinearMap)
    have hder_leib : ∀ a b : Q, der (a * b) = der a * b + a * der b := by
      intro a b
      change (TensorProduct.rid ℂ Q).toLinearMap
        ((LinearMap.lTensor Q D) (ΔQ (a * b))) = _
      rw [map_mul]
      have hgen : ∀ u v : Q ⊗[ℂ] Q,
          (TensorProduct.rid ℂ Q).toLinearMap ((LinearMap.lTensor Q D) (u * v)) =
          (TensorProduct.rid ℂ Q).toLinearMap ((LinearMap.lTensor Q D) u) *
            (TensorProduct.rid ℂ Q).toLinearMap ((LinearMap.lTensor Q εQ.toLinearMap) v) +
          (TensorProduct.rid ℂ Q).toLinearMap ((LinearMap.lTensor Q εQ.toLinearMap) u) *
            (TensorProduct.rid ℂ Q).toLinearMap ((LinearMap.lTensor Q D) v) := by
        intro u v
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul u1 u2 =>
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul v1 v2 =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
              LinearEquiv.coe_coe, TensorProduct.rid_tmul, hD_leib, AlgHom.toLinearMap_apply,
              add_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
            congr 1 <;> rw [mul_comm]
          | add v1 v2 ih1 ih2 =>
            simp only [mul_add, map_add]
            rw [ih1, ih2]
            abel
        | add u1 u2 ih1 ih2 =>
          simp only [add_mul, map_add]
          rw [ih1, ih2]
          abel
      rw [hgen, hΔQ_right, hΔQ_right]
      rfl
    have hder_pow : ∀ k : ℕ, der (x ^ (k + 1)) = ((k + 1 : ℕ) : ℂ) • (x ^ k * der x) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, hder_leib, ih, pow_succ]
        have hcomm : (x ^ k * der x) * x = x ^ k * x * der x := by ring
        rw [smul_mul_assoc, hcomm]
        simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hεderx : εQ (der x) = 1 := by
      change εQ ((TensorProduct.rid ℂ Q).toLinearMap ((LinearMap.lTensor Q D) (ΔQ x))) = 1
      have haux : ∀ t : Q ⊗[ℂ] Q,
          εQ ((TensorProduct.rid ℂ Q).toLinearMap ((LinearMap.lTensor Q D) t)) =
          D ((TensorProduct.lid ℂ Q).toLinearMap ((LinearMap.rTensor Q εQ.toLinearMap) t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
            TensorProduct.rid_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul,
            AlgHom.toLinearMap_apply, mul_comm]
        | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
      rw [haux, hΔQ_left, hDx]
    have hderx_unit : IsUnit (der x) := by
      have hy : der x - 1 ∈ mQ := by rw [hmQ_eq]; change εQ (der x - 1) = 0; simp [hεderx]
      have hnil : IsNilpotent (der x - 1) := ⟨N, by
        have : (der x - 1) ^ N ∈ mQ ^ N := Ideal.pow_mem_pow hy N
        rw [hmQ_pow] at this
        exact Ideal.mem_bot.mp this⟩
      have hu := hnil.isUnit_one_add
      simpa using hu
    have hx_nil : ∃ r : ℕ, x ^ (r + 1) = 0 := ⟨N - 1, by
      have : x ^ N ∈ mQ ^ N := Ideal.pow_mem_pow hx_m N
      rw [hmQ_pow] at this
      have hN' : N - 1 + 1 = N := Nat.sub_add_cancel hN1
      rw [hN']
      exact Ideal.mem_bot.mp this⟩
    let _ : DecidablePred (fun r : ℕ => x ^ (r + 1) = 0) := Classical.decPred _
    let r : ℕ := Nat.find hx_nil
    have hr : x ^ (r + 1) = 0 := Nat.find_spec hx_nil
    have hr_ne : x ^ r ≠ 0 := by
      cases hr_eq : r with
      | zero =>
        intro h1
        have : εQ (1 : Q) = 0 := by rw [← pow_zero x, h1, map_zero]
        rw [map_one] at this
        exact one_ne_zero this
      | succ r' =>
        have hlt : r' < Nat.find hx_nil := by
          change r' < r
          rw [hr_eq]
          exact Nat.lt_succ_self r'
        exact Nat.find_min hx_nil hlt
    have h0 : ((r + 1 : ℕ) : ℂ) • (x ^ r * der x) = 0 := by
      rw [← hder_pow r, hr, map_zero]
    have hc_ne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hprod0 : x ^ r * der x = 0 := (smul_eq_zero.mp h0).resolve_left hc_ne
    obtain ⟨u, hu⟩ := hderx_unit
    have hxr0 : x ^ r = 0 := by
      calc
        x ^ r = (x ^ r * (u : Q)) * (u⁻¹ : Qˣ) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 * (u⁻¹ : Qˣ) := by rw [hu, hprod0]
        _ = 0 := zero_mul _
    exact hr_ne hxr0
  have hIleJ : I ≤ J := by
    intro x hx
    have : π x ∈ mQ := Ideal.mem_map_of_mem π.toRingHom hx
    rw [hmQ_zero] at this
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (Ideal.mem_bot.mp this)
  apply le_antisymm
  · rcases eq_or_lt_of_le hN1 with rfl | hN2
    · simpa [J] using hstab.le
    · exact hIleJ.trans (Ideal.pow_le_pow_right hN2)
  · exact Ideal.pow_le_self (by norm_num)

/-- Existence of an integral `e ∈ Carrier A` with `ε(e) = 1` and `e * y = ε(y) • e`. -/
lemma exists_integral (A : HCat) :
    ∃ e : Carrier A, cCounit A e = 1 ∧ ∀ y : Carrier A, e * y = cCounit A y • e := by
  have hfg : (augIdeal A).FG := by
    have : IsNoetherian ℂ (Carrier A) := isNoetherian_of_isNoetherianRing_of_finite ℂ (Carrier A)
    have hfgC : ((augIdeal A).restrictScalars ℂ).FG :=
      IsNoetherian.noetherian ((augIdeal A).restrictScalars ℂ)
    obtain ⟨s, hs⟩ := hfgC
    refine ⟨s, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      have : x ∈ (augIdeal A).restrictScalars ℂ := by
        rw [← hs]; exact Submodule.subset_span hx
      exact this
    · intro x hx
      have hx' : x ∈ Submodule.span ℂ (s : Set (Carrier A)) := by rwa [hs]
      exact Submodule.span_subset_span ℂ (Carrier A) (s : Set (Carrier A)) hx'
  have hle : augIdeal A ≤ augIdeal A • augIdeal A := by
    rw [smul_eq_mul, ← pow_two, ← augIdeal_eq_sq A]
  obtain ⟨e, he_sub, he_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (augIdeal A) (augIdeal A) hfg hle
  have he1 : cCounit A e = 1 := by
    have h0 : cCounit A (e - 1) = 0 := he_sub
    have : cCounit A e - 1 = 0 := by simpa [map_sub, cCounit_one] using h0
    exact sub_eq_zero.mp this
  refine ⟨e, he1, fun y => ?_⟩
  have hyI : y - cCounit A y • (1 : Carrier A) ∈ augIdeal A := by
    rw [mem_augIdeal_iff, map_sub, map_smul, cCounit_one, smul_eq_mul, mul_one, sub_self]
  have h0 : e * (y - cCounit A y • (1 : Carrier A)) = 0 := he_ann _ hyI
  rw [mul_sub, mul_smul_comm, mul_one] at h0
  exact sub_eq_zero.mp h0

/-- Left translation `τ_χ : Carrier A →ₐ[ℂ] Carrier A` by a character `χ : CharMul A`. -/
noncomputable def transAlgHom {A : HCat} (χ : CharMul A) : Carrier A →ₐ[ℂ] Carrier A :=
  (Algebra.TensorProduct.lid ℂ (Carrier A)).toAlgHom.comp
    ((Algebra.TensorProduct.map χ.hom (AlgHom.id ℂ (Carrier A))).comp (cComulAlgHom A))

lemma transAlgHom_apply {A : HCat} (χ : CharMul A) (x : Carrier A) :
    transAlgHom χ x =
      (TensorProduct.lid ℂ (Carrier A)).toLinearMap
        ((LinearMap.rTensor (Carrier A) χ.hom.toLinearMap) (cComul A x)) := by
  change (Algebra.TensorProduct.lid ℂ (Carrier A))
      ((Algebra.TensorProduct.map χ.hom (AlgHom.id ℂ (Carrier A))) (cComul A x)) = _
  generalize cComul A x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]

lemma transAlgHom_one (A : HCat) : transAlgHom (1 : CharMul A) = AlgHom.id ℂ (Carrier A) := by
  ext x
  rw [transAlgHom_apply]
  exact cComul_counit_left A x

lemma transAlgHom_mul {A : HCat} (χ ψ : CharMul A) :
    (transAlgHom χ).comp (transAlgHom ψ) = transAlgHom (ψ * χ) := by
  ext x
  change transAlgHom χ (transAlgHom ψ x) = transAlgHom (ψ * χ) x
  rw [transAlgHom_apply, transAlgHom_apply, transAlgHom_apply]
  let m3 : (Carrier A ⊗[ℂ] (Carrier A ⊗[ℂ] Carrier A)) →ₗ[ℂ] Carrier A :=
    TensorProduct.lift
      { toFun := fun a =>
          TensorProduct.lift
            { toFun := fun b =>
                { toFun := fun c => (ψ.hom a * χ.hom b) • c
                  map_add' := fun c1 c2 => smul_add _ _ _
                  map_smul' := fun r c => smul_comm _ _ _ }
              map_add' := fun b1 b2 => by ext c; simp [mul_add, add_smul]
              map_smul' := fun r b => by ext c; simp [mul_left_comm, smul_smul] }
        map_add' := fun a1 a2 => by
          apply TensorProduct.ext'; intro b c; simp [add_mul, add_smul]
        map_smul' := fun r a => by
          apply TensorProduct.ext'; intro b c; simp [mul_assoc, smul_smul] }
  have hL : ∀ t : Carrier A ⊗[ℂ] Carrier A,
      (TensorProduct.lid ℂ (Carrier A)).toLinearMap
        ((LinearMap.rTensor (Carrier A) χ.hom.toLinearMap)
          (cComul A ((TensorProduct.lid ℂ (Carrier A)).toLinearMap
            ((LinearMap.rTensor (Carrier A) ψ.hom.toLinearMap) t)))) =
      m3 ((LinearMap.lTensor (Carrier A) (cComul A)) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul,
        LinearMap.lTensor_tmul]
      generalize cComul A b = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul b1 b2 => simp [m3, smul_smul]
      | add u1 u2 ih1 ih2 =>
        simp only [TensorProduct.tmul_add, map_add, smul_add]
        rw [ih1, ih2]
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  have hR : ∀ t : Carrier A ⊗[ℂ] Carrier A,
      (TensorProduct.lid ℂ (Carrier A)).toLinearMap
        ((LinearMap.rTensor (Carrier A) (ψ * χ).hom.toLinearMap) t) =
      m3 ((TensorProduct.assoc ℂ (Carrier A) (Carrier A) (Carrier A)).toLinearMap
        ((LinearMap.rTensor (Carrier A) (cComul A)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      change (convMul ψ.hom χ.hom a) • c = _
      rw [convMul_apply, LinearMap.rTensor_tmul]
      generalize cComul A a = u
      induction u using TensorProduct.induction_on with
      | zero => simp [TensorProduct.zero_tmul]
      | tmul a1 a2 => simp [m3]
      | add u1 u2 ih1 ih2 =>
        simp only [map_add, add_smul, TensorProduct.add_tmul]
        rw [ih1, ih2]
    | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]
  rw [hL, ← cComul_coassoc, ← hR]

lemma eval_transAlgHom {A : HCat} (χ ψ : CharMul A) (x : Carrier A) :
    ψ.hom (transAlgHom χ x) = (χ * ψ).hom x := by
  rw [transAlgHom_apply]
  change _ = convMul χ.hom ψ.hom x
  rw [convMul_apply]
  generalize cComul A x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]

/-- Evaluation `ℂ`-linear map `Carrier A →ₗ[ℂ] (Additive (CharMul A) → ℂ)`. -/
noncomputable def evalLM (A : HCat) : Carrier A →ₗ[ℂ] (Additive (CharMul A) → ℂ) :=
  { toFun := fun x χ => (Additive.toMul χ).hom x
    map_add' := fun x y => funext fun _ => map_add _ x y
    map_smul' := fun r x => funext fun _ => map_smul _ r x }

/-- Evaluation `ℂ`-linear map `A.X →ₗ[ℂ] (Additive (CharMul A) → ℂ)`. -/
noncomputable def evalBaseLM (A : HCat) : A.X →ₗ[ℂ] (Additive (CharMul A) → ℂ) :=
  (evalLM A).comp (toCarrier A).toLinearMap

lemma evalLM_injective (A : HCat) : Function.Injective (evalLM A) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hx_eval : ∀ χ : CharMul A, χ.hom x = 0 := fun χ => congrFun hx (Additive.ofMul χ)
  let ann : Ideal (Carrier A) :=
    { carrier := {a : Carrier A | a * x = 0}
      add_mem' := fun {a b} ha hb => by change (a + b) * x = 0; rw [add_mul, ha, hb, add_zero]
      zero_mem' := zero_mul x
      smul_mem' := fun r {a} ha => by change (r * a) * x = 0; rw [mul_assoc, ha, mul_zero] }
  have hann_ne : ann ≠ ⊤ := by
    intro htop
    have h1 : (1 : Carrier A) ∈ ann := htop ▸ Submodule.mem_top
    exact hx0 (by simpa [ann] using h1)
  obtain ⟨M, hM, hannM⟩ := Ideal.exists_le_maximal ann hann_ne
  let _ : Field (Carrier A ⧸ M) := Ideal.Quotient.field M
  have hfinQ : Module.Finite ℂ (Carrier A ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ M).toLinearMap Ideal.Quotient.mk_surjective
  have hintQ : Algebra.IsIntegral ℂ (Carrier A ⧸ M) := Algebra.IsIntegral.of_finite ℂ _
  have hbij : Function.Bijective (algebraMap ℂ (Carrier A ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := Carrier A ⧸ M)
  let eM : ℂ ≃ₐ[ℂ] (Carrier A ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId ℂ _) hbij
  let χ : CharMul A := ⟨eM.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M)⟩
  have hkerχ : ∀ a : Carrier A, χ.hom a = 0 ↔ a ∈ M := fun a => by
    change eM.symm (Ideal.Quotient.mk M a) = 0 ↔ a ∈ M
    rw [map_eq_zero_iff _ eM.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨e, he1, hemul⟩ := exists_integral A
  let eχ : Carrier A := transAlgHom χ⁻¹ e
  have hχe : χ.hom eχ = 1 := by
    rw [eval_transAlgHom, inv_mul_cancel]
    exact he1
  have heχ_x : eχ * x = 0 := by
    have hτ : transAlgHom χ (eχ * x) = 0 := by
      rw [map_mul]
      have h1 : transAlgHom χ eχ = e := by
        have := congrArg (fun f : Carrier A →ₐ[ℂ] Carrier A => f e) (transAlgHom_mul χ χ⁻¹)
        simpa [eχ, inv_mul_cancel, transAlgHom_one] using this
      rw [h1, hemul]
      have hε : cCounit A (transAlgHom χ x) = 0 := by
        have h1 := eval_transAlgHom χ (1 : CharMul A) x
        change cCounit A (transAlgHom χ x) = (χ * 1).hom x at h1
        simpa [hx_eval χ] using h1
      rw [hε, zero_smul]
    have := congrArg (transAlgHom χ⁻¹) hτ
    have h2 : transAlgHom χ⁻¹ (transAlgHom χ (eχ * x)) = eχ * x := by
      have := congrArg (fun f : Carrier A →ₐ[ℂ] Carrier A => f (eχ * x)) (transAlgHom_mul χ⁻¹ χ)
      simpa [mul_inv_cancel, transAlgHom_one] using this
    rw [h2, map_zero] at this
    exact this
  have heχ_M : eχ ∈ M := hannM heχ_x
  have h0 : χ.hom eχ = 0 := (hkerχ eχ).mpr heχ_M
  rw [hχe] at h0
  exact one_ne_zero h0

lemma evalLM_surjective (A : HCat) : Function.Surjective (evalLM A) := by
  let _ : Fintype (CharMul A) := Fintype.ofFinite _
  let _ : Fintype (Additive (CharMul A)) := Fintype.ofFinite _
  let _ : DecidableEq (Additive (CharMul A)) := Classical.decEq _
  by_contra hnsurj
  have hne : LinearMap.range (evalLM A) ≠ ⊤ := by
    intro htop
    apply hnsurj
    intro y
    have : y ∈ LinearMap.range (evalLM A) := htop ▸ Submodule.mem_top
    exact this
  obtain ⟨y, _, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  obtain ⟨lam, hlam_sub, hlamy⟩ := LinearMap.exists_extend_of_notMem
    (0 : LinearMap.range (evalLM A) →ₗ[ℂ] ℂ) hy (1 : ℂ)
  have hlam_range : ∀ x : Carrier A, lam (evalLM A x) = 0 := fun x =>
    congrArg (fun f : LinearMap.range (evalLM A) →ₗ[ℂ] ℂ => f ⟨evalLM A x, ⟨x, rfl⟩⟩) hlam_sub
  let c : (Carrier A →ₐ[ℂ] ℂ) → ℂ := fun χ => lam (delta (Additive.ofMul (⟨χ⟩ : CharMul A)))
  have hsum0 : ∑ χ : CharMul A, c χ.hom • χ.hom.toLinearMap = 0 := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      AlgHom.toLinearMap_apply]
    have hx := hlam_range x
    rw [fun_eq_sum_delta (evalLM A x), map_sum] at hx
    have hrew : (∑ m : Additive (CharMul A), lam (evalLM A x m • delta m)) =
        ∑ χ : CharMul A, c χ.hom * χ.hom x := by
      let eAdd : CharMul A ≃ Additive (CharMul A) := Additive.ofMul
      rw [← Equiv.sum_comp eAdd]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    rw [← hrew]
    exact hx
  have hli := linearIndependent_algHom_toLinearMap ℂ (Carrier A) ℂ
  let _ : Fintype (Carrier A →ₐ[ℂ] ℂ) := Fintype.ofFinite (Carrier A →ₐ[ℂ] ℂ)
  have hsum0' : ∑ χ ∈ (Finset.univ : Finset (Carrier A →ₐ[ℂ] ℂ)), c χ • χ.toLinearMap = 0 := by
    let eC : CharMul A ≃ (Carrier A →ₐ[ℂ] ℂ) :=
      { toFun := CharMul.hom
        invFun := CharMul.mk
        left_inv := fun ⟨_⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eC]
    exact hsum0
  have hc0 : ∀ χ : Carrier A →ₐ[ℂ] ℂ, c χ = 0 :=
    fun χ => (Fintype.linearIndependent_iff.mp hli) c hsum0' χ
  have hlamy0 : lam y = 0 := by
    rw [fun_eq_sum_delta y, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul]
    have : lam (delta m) = c (Additive.toMul m).hom := rfl
    rw [this, hc0, smul_zero]
  rw [hlamy0] at hlamy
  exact zero_ne_one hlamy

/-- Evaluation morphism `A.X ⟶ funObj (charFinAb A)` in `FinVectC`. -/
noncomputable def evalFG (A : HCat) : A.X ⟶ funObj (charFinAb A) :=
  fgHom (K := A.X) (L := funObj (charFinAb A)) (evalBaseLM A)

lemma evalBaseLM_isBimonHom (A : HCat) : IsBimonHom (evalFG A) := by
  let _ : Fintype (Additive (CharMul A)) := Fintype.ofFinite _
  let _ : DecidableEq (Additive (CharMul A)) := Classical.decEq _
  refine
    { one_hom := by
        apply fg_hom_ext_apply; intro (c : ℂ); funext m
        change (Additive.toMul m).hom (toCarrier A ((η[A.X]).hom.hom c)) = c
        have hη : toCarrier A ((η[A.X]).hom.hom c) = c • (1 : Carrier A) :=
          Carrier.ext (by
            have hsm := (η[A.X]).hom.hom.map_smul c (1 : ℂ)
            change (η[A.X]).hom.hom c = c • (η[A.X]).hom.hom (1 : ℂ)
            simpa using hsm)
        rw [hη, map_smul, map_one, smul_eq_mul, mul_one]
      mul_hom := by
        apply fg_hom_ext_tmul; intro x y; funext m
        change (Additive.toMul m).hom (toCarrier A x * toCarrier A y) = _
        rw [map_mul]; rfl
      hom_counit := by
        apply fg_hom_ext_apply; intro x
        rfl
      hom_comul := by
        apply fg_hom_ext_apply; intro x
        change funComulLM (charFinAb A) (evalLM A (toCarrier A x)) =
          TensorProduct.map (evalBaseLM A) (evalBaseLM A) ((Δ[A.X]).hom.hom x)
        have hpair : ∀ t : A.X ⊗[ℂ] A.X,
            TensorProduct.map (evalBaseLM A) (evalBaseLM A) t =
            ∑ m1 : Additive (CharMul A), ∑ m2 : Additive (CharMul A),
              ((TensorProduct.lift (LinearMap.mul ℂ ℂ))
                ((TensorProduct.map (Additive.toMul m1).hom.toLinearMap
                  (Additive.toMul m2).hom.toLinearMap)
                  (TensorProduct.map (toCarrier A).toLinearMap (toCarrier A).toLinearMap t))) •
                (delta m1 ⊗ₜ[ℂ] delta m2) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            rw [TensorProduct.map_tmul]
            conv_lhs =>
              rw [fun_eq_sum_delta (evalBaseLM A a), fun_eq_sum_delta (evalBaseLM A b)]
            simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum,
              TensorProduct.smul_tmul_smul]
            rw [Finset.sum_comm]
            rfl
          | add u v ihu ihv =>
            simp only [map_add, add_smul, Finset.sum_add_distrib]
            rw [ihu, ihv]
        rw [hpair]
        refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
        let m1' : Additive (CharMul A) := m1
        let m2' : Additive (CharMul A) := m2
        have hc := convMul_apply (Additive.toMul m1').hom (Additive.toMul m2').hom (toCarrier A x)
        exact congrArg (fun z : ℂ => z • (delta m1' ⊗ₜ[ℂ] delta m2')) hc }

/-- Evaluation isomorphism `A ≅ funHopf (charFinAb A)` in `HCat`. -/
noncomputable def evalIso (A : HCat) : A ≅ funHopf (charFinAb A) :=
  let eLin : A.X ≃ₗ[ℂ] (funObj (charFinAb A) : FinVectC) :=
    (toCarrier A).trans
      (LinearEquiv.ofBijective (evalLM A) ⟨evalLM_injective A, evalLM_surjective A⟩)
  have hBim : IsBimonHom (evalFG A) := evalBaseLM_isBimonHom A
  let iFG : A.X ≅ funObj (charFinAb A) := fgIso eLin
  have hhi : iFG.hom = evalFG A := rfl
  have hBimInv : IsBimonHom iFG.inv :=
    { one_hom := by
        rw [← cancel_mono iFG.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, hhi]
        exact (IsMonHom.one_hom (f := evalFG A)).symm
      mul_hom := by
        rw [← cancel_mono iFG.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have hmul := IsMonHom.mul_hom (f := evalFG A)
        rw [← hhi] at hmul
        calc
          μ[funObj (charFinAb A)] =
              ((iFG.inv ≫ iFG.hom) ⊗ₘ (iFG.inv ≫ iFG.hom)) ≫ μ[funObj (charFinAb A)] := by
            simp
          _ = (iFG.inv ⊗ₘ iFG.inv) ≫ (iFG.hom ⊗ₘ iFG.hom) ≫ μ[funObj (charFinAb A)] := by
            rw [← tensorHom_comp_tensorHom, Category.assoc]
          _ = (iFG.inv ⊗ₘ iFG.inv) ≫ μ[A.X] ≫ iFG.hom := by
            rw [← hmul]
          _ = ((iFG.inv ⊗ₘ iFG.inv) ≫ μ[A.X]) ≫ iFG.hom := (Category.assoc _ _ _).symm
      hom_counit := by
        rw [← cancel_epi iFG.hom, Iso.hom_inv_id_assoc, hhi]
        exact (IsComonHom.hom_counit (f := evalFG A)).symm
      hom_comul := by
        rw [← cancel_epi iFG.hom, Iso.hom_inv_id_assoc]
        have hcom := IsComonHom.hom_comul (f := evalFG A)
        rw [← hhi] at hcom
        calc
          Δ[A.X] = Δ[A.X] ≫ (iFG.hom ⊗ₘ iFG.hom) ≫ (iFG.inv ⊗ₘ iFG.inv) := by
            rw [← Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
              id_tensorHom_id, Category.comp_id]
          _ = (iFG.hom ≫ Δ[funObj (charFinAb A)]) ≫ (iFG.inv ⊗ₘ iFG.inv) := by
            rw [← Category.assoc, hcom]
          _ = iFG.hom ≫ Δ[funObj (charFinAb A)] ≫ (iFG.inv ⊗ₘ iFG.inv) := Category.assoc _ _ _ }
  { hom := @mkHCatHom A (funHopf (charFinAb A)) (evalFG A) hBim
    inv := @mkHCatHom (funHopf (charFinAb A)) A iFG.inv hBimInv
    hom_inv_id := hcat_hom_ext (fg_hom_ext_apply fun x => eLin.left_inv x)
    inv_hom_id := hcat_hom_ext (fg_hom_ext_apply fun y => eLin.right_inv y) }

/-! ### Section 7: Counit isomorphism, equivalence `HCat ≌ FinAbCatᵒᵖ`, and `OMA.disproof` -/

/-- Evaluation of functions at `m : M.obj` gives a character of `funHopf M`. -/
noncomputable def pointChar (M : FinAbCat) (m : M.obj) : CharMul (funHopf M) :=
  ⟨{ toFun := fun f => f.val m
     map_one' := rfl
     map_mul' := fun _ _ => rfl
     map_zero' := rfl
     map_add' := fun _ _ => rfl
     commutes' := fun c => mul_one c }⟩

/-- Additive isomorphism `M ≃+ Additive (CharMul (funHopf M))`. -/
noncomputable def pointCharEquiv (M : FinAbCat) :
    M.obj ≃+ Additive (CharMul (funHopf M)) :=
  let _ : Fintype M.obj := Fintype.ofFinite M.obj
  let _ : DecidableEq M.obj := Classical.decEq M.obj
  AddEquiv.ofBijective
    ({ toFun := fun m => Additive.ofMul (pointChar M m)
       map_zero' := rfl
       map_add' := fun m1 m2 => by
         change Additive.ofMul (pointChar M (m1 + m2)) =
           Additive.ofMul (pointChar M m1 * pointChar M m2)
         congr 1
         apply CharMul.ext
         ext f
         change f.val (m1 + m2) = convMul (pointChar M m1).hom (pointChar M m2).hom f
         rw [convMul_apply]
         change f.val (m1 + m2) = (TensorProduct.lift (LinearMap.mul ℂ ℂ))
           ((TensorProduct.map (pointChar M m1).hom.toLinearMap (pointChar M m2).hom.toLinearMap)
             (TensorProduct.map (toCarrier (funHopf M)).toLinearMap
               (toCarrier (funHopf M)).toLinearMap (funComulLM M f.val)))
         rw [funComulLM_eq_sum M f.val, map_sum, map_sum, map_sum]
         symm
         rw [Finset.sum_eq_single m1]
         · change delta m1 m1 * f.val (m1 + m2) = f.val (m1 + m2)
           simp [delta]
         · intro x _ hx
           change delta x m1 * f.val (x + m2) = 0
           simp [delta, Ne.symm hx]
         · intro hmem; exact (hmem (Finset.mem_univ _)).elim } :
      M.obj →+ Additive (CharMul (funHopf M)))
    ⟨fun m1 m2 h => by
      have h1 : pointChar M m1 = pointChar M m2 := Additive.ofMul.injective h
      have h2 := congrArg (fun χ : CharMul (funHopf M) => χ.hom ⟨delta m1⟩) h1
      change delta m1 m1 = delta m1 m2 at h2
      by_contra hne
      simp [delta, hne, eq_comm] at h2,
     fun χ => by
      let ψ := Additive.toMul χ
      have hsum1 : ∑ m : M.obj, ψ.hom ⟨delta m⟩ = 1 := by
        rw [← map_sum]
        have h1 : (∑ m : M.obj, (⟨delta m⟩ : Carrier (funHopf M))) = 1 := by
          apply Carrier.ext
          change (toCarrier (funHopf M)).symm (∑ m : M.obj, toCarrier (funHopf M) (delta m)) =
            fun _ => (1 : ℂ)
          rw [map_sum]
          funext k
          simp [delta, Finset.sum_apply, Pi.single_apply]
        rw [h1, map_one]
      have hex : ∃ m : M.obj, ψ.hom ⟨delta m⟩ ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ m : M.obj, ψ.hom ⟨delta m⟩ = 0 := Finset.sum_eq_zero fun m _ => hall m
        rw [this] at hsum1
        exact zero_ne_one hsum1
      obtain ⟨m0, hm0⟩ := hex
      have hidem : ∀ m : M.obj, (⟨delta m⟩ : Carrier (funHopf M)) * ⟨delta m⟩ = ⟨delta m⟩ :=
        fun m => Carrier.ext (by
          change delta m * delta m = delta m
          funext k; by_cases hk : k = m <;> simp [delta, hk])
      have hval1 : ψ.hom ⟨delta m0⟩ = 1 := by
        have hsq : ψ.hom ⟨delta m0⟩ * ψ.hom ⟨delta m0⟩ = ψ.hom ⟨delta m0⟩ := by
          rw [← map_mul, hidem]
        exact mul_left_cancel₀ hm0 (by simpa using hsq)
      have horth : ∀ m : M.obj, m ≠ m0 → ψ.hom ⟨delta m⟩ = 0 := fun m hne => by
        have h0 : (⟨delta m0⟩ : Carrier (funHopf M)) * ⟨delta m⟩ = 0 := Carrier.ext (by
          change delta m0 * delta m = 0
          funext k
          by_cases hk : k = m0
          · subst hk; simp [delta, hne, eq_comm]
          · simp [delta, hk])
        have hmul0 : ψ.hom ⟨delta m0⟩ * ψ.hom ⟨delta m⟩ = 0 := by
          rw [← map_mul, h0, map_zero]
        simpa [hval1] using hmul0
      refine ⟨m0, ?_⟩
      change Additive.ofMul (pointChar M m0) = χ
      apply Additive.toMul.injective
      apply CharMul.ext
      ext f
      change f.val m0 = ψ.hom f
      have hf : f = ∑ m : M.obj, f.val m • (⟨delta m⟩ : Carrier (funHopf M)) := by
        apply Carrier.ext
        change f.val = (toCarrier (funHopf M)).symm
          (∑ m : M.obj, f.val m • toCarrier (funHopf M) (delta m))
        rw [map_sum]
        exact fun_eq_sum_delta f.val
      conv_rhs => rw [hf]
      rw [map_sum]
      have hterm : ∀ m : M.obj, ψ.hom (f.val m • ⟨delta m⟩) = if m = m0 then f.val m0 else 0 := by
        intro m
        rw [map_smul, smul_eq_mul]
        by_cases hm : m = m0
        · subst hm; simp [hval1]
        · simp [hm, horth m hm]
      simp_rw [hterm]
      simp⟩

/-- Natural isomorphism `funFunctor ⋙ charFunctor ≅ 𝟭 FinAbCatᵒᵖ`. -/
noncomputable def counitIso : funFunctor ⋙ charFunctor ≅ 𝟭 FinAbCatᵒᵖ :=
  NatIso.ofComponents
    (fun M => Iso.op
      { hom := isFinAb.homMk (AddCommGrpCat.ofHom (pointCharEquiv M.unop).toAddMonoidHom)
        inv := isFinAb.homMk (AddCommGrpCat.ofHom (pointCharEquiv M.unop).symm.toAddMonoidHom)
        hom_inv_id := by
          apply ObjectProperty.hom_ext; ext x; exact (pointCharEquiv M.unop).left_inv x
        inv_hom_id := by
          apply ObjectProperty.hom_ext; ext x; exact (pointCharEquiv M.unop).right_inv x })
    (fun {M N} φ => by
      apply Quiver.Hom.unop_inj
      apply ObjectProperty.hom_ext
      ext x
      apply Additive.toMul.injective
      exact CharMul.ext (by ext f; rfl))

/-- Natural isomorphism `𝟭 HCat ≅ charFunctor ⋙ funFunctor`. -/
noncomputable def unitIso : 𝟭 HCat ≅ charFunctor ⋙ funFunctor :=
  NatIso.ofComponents evalIso (fun {_ _} _ =>
    hcat_hom_ext (fg_hom_ext_apply fun _ => funext fun _ => rfl))

/-- Categorical equivalence `HCat ≌ FinAbCatᵒᵖ`. -/
noncomputable def hopfEquivFinAbOp : HCat ≌ FinAbCatᵒᵖ :=
  CategoryTheory.Equivalence.mk charFunctor funFunctor unitIso counitIso

/-- `Abelian` instance on `HCat` transported from `FinAbCatᵒᵖ`. -/
noncomputable abbrev hcatAbelian : Abelian HCat :=
  let _ : Preadditive HCat := Preadditive.ofFullyFaithful hopfEquivFinAbOp.fullyFaithfulFunctor
  let _ : HasFiniteProducts HCat := ⟨fun _ =>
    Adjunction.hasLimitsOfShape_of_equivalence hopfEquivFinAbOp.functor⟩
  abelianOfEquivalence hopfEquivFinAbOp.functor

lemma hcat_not_enoughProjectives : ¬ EnoughProjectives HCat := by
  intro hEP
  have h1 : EnoughProjectives FinAbCatᵒᵖ := by
    constructor
    intro X
    let pres := (EnoughProjectives.presentation (hopfEquivFinAbOp.inverse.obj X)).some
    have hP : Projective (hopfEquivFinAbOp.functor.obj pres.p) :=
      hopfEquivFinAbOp.toAdjunction.map_projective pres.p pres.projective
    have hepi : Epi (hopfEquivFinAbOp.functor.map pres.f ≫ hopfEquivFinAbOp.counitIso.hom.app X) :=
      epi_comp _ _
    exact ⟨{ p := hopfEquivFinAbOp.functor.obj pres.p
             projective := hP
             f := hopfEquivFinAbOp.functor.map pres.f ≫ hopfEquivFinAbOp.counitIso.hom.app X
             epi := hepi }⟩
  have h2 : EnoughInjectives FinAbCat := Injective.enoughInjectives_of_enoughProjectives_op
  exact finAbCat_not_enoughInjectives h2

lemma hcat_not_enoughInjectives : ¬ EnoughInjectives HCat := by
  intro hEI
  have h1 : EnoughInjectives FinAbCatᵒᵖ :=
    EnoughInjectives.of_equivalence hopfEquivFinAbOp.inverse
  have h2 : EnoughProjectives FinAbCat := Injective.enoughProjectives_of_enoughInjectives_op
  exact finAbCat_not_enoughProjectives h2

theorem disproof :
    ¬ (∀ (C : Type 1) [Category.{0} C] [Abelian C] [MonoidalCategory.{0} C] [SymmetricCategory C]
      [∀ X : C, Limits.PreservesFiniteLimits (tensorLeft X)]
      [∀ X : C, Limits.PreservesFiniteColimits (tensorLeft X)]
      [∀ X : C, Limits.PreservesFiniteLimits (tensorRight X)]
      [∀ X : C, Limits.PreservesFiniteColimits (tensorRight X)]
      [Abelian (OMA.S_mo_285204.CommCocommHopf C)],
      EnoughProjectives (OMA.S_mo_285204.CommCocommHopf C) ∨
        EnoughInjectives (OMA.S_mo_285204.CommCocommHopf C)) := by
  intro hmain
  have hFL : ∀ X : FinVectC, PreservesFiniteLimits (tensorLeft X) :=
    finVectC_tensorLeft_preservesFiniteLimits
  have hFC : ∀ X : FinVectC, PreservesFiniteColimits (tensorLeft X) :=
    finVectC_tensorLeft_preservesFiniteColimits
  have hRL : ∀ X : FinVectC, PreservesFiniteLimits (tensorRight X) :=
    finVectC_tensorRight_preservesFiniteLimits
  have hRC : ∀ X : FinVectC, PreservesFiniteColimits (tensorRight X) :=
    finVectC_tensorRight_preservesFiniteColimits
  have h := @hmain FinVectC inferInstance inferInstance inferInstance inferInstance
    hFL hFC hRL hRC hcatAbelian
  rcases h with hEP | hEI
  · exact hcat_not_enoughProjectives hEP
  · exact hcat_not_enoughInjectives hEI

end OMA.P_mo_285204

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285204.main) :=
  OMA.P_mo_285204.disproof
