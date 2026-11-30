import OMAStatements.S_mo_507953
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.TensorProduct.Basic

namespace Mo507953

open scoped TensorProduct Polynomial

private lemma isLocalization_fst (S T : Type) [CommRing S] [CommRing T] :
    @IsLocalization.Away (S × T) _ ((1 : S), (0 : T)) S _ (RingHom.fst S T).toAlgebra := by
  let _ : Algebra (S × T) S := (RingHom.fst S T).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, n, rfl⟩
    simp [RingHom.algebraMap_toAlgebra]
  · intro s
    refine ⟨((s, (0 : T)), ⟨1, 0, by simp⟩), ?_⟩
    simp [RingHom.algebraMap_toAlgebra]
  · intro x y h
    refine ⟨⟨((1 : S), (0 : T)), 1, by simp⟩, ?_⟩
    ext
    · simpa [RingHom.algebraMap_toAlgebra] using h
    · simp

private lemma isLocalization_snd (S T : Type) [CommRing S] [CommRing T] :
    @IsLocalization.Away (S × T) _ ((0 : S), (1 : T)) T _ (RingHom.snd S T).toAlgebra := by
  let _ : Algebra (S × T) T := (RingHom.snd S T).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, n, rfl⟩
    simp [RingHom.algebraMap_toAlgebra]
  · intro t
    refine ⟨(((0 : S), t), ⟨1, 0, by simp⟩), ?_⟩
    simp [RingHom.algebraMap_toAlgebra]
  · intro x y h
    refine ⟨⟨((0 : S), (1 : T)), 1, by simp⟩, ?_⟩
    ext
    · simp
    · simpa [RingHom.algebraMap_toAlgebra] using h

private lemma smooth_prod (S T : Type) [CommRing S] [CommRing T] [Algebra ℚ S] [Algebra ℚ T]
    [Algebra.Smooth ℚ S] [Algebra.Smooth ℚ T] : Algebra.Smooth ℚ (S × T) := by
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap ℚ (S × T))
    {((1 : S), (0 : T)), ((0 : S), (1 : T))} ?_ ?_
  · rw [Ideal.eq_top_iff_one]
    have h1 : ((1 : S), (0 : T)) ∈ Ideal.span {((1 : S), (0 : T)), ((0 : S), (1 : T))} :=
      Ideal.subset_span (by simp)
    have h2 : ((0 : S), (1 : T)) ∈ Ideal.span {((1 : S), (0 : T)), ((0 : S), (1 : T))} :=
      Ideal.subset_span (by simp)
    have hsum : ((1 : S), (0 : T)) + ((0 : S), (1 : T)) ∈
        Ideal.span {((1 : S), (0 : T)), ((0 : S), (1 : T))} := Ideal.add_mem _ h1 h2
    have hone : ((1 : S), (0 : T)) + ((0 : S), (1 : T)) = (1 : S × T) := by ext <;> simp
    rwa [hone] at hsum
  · rintro ⟨r, hr⟩
    rcases hr with rfl | rfl
    · let _ : Algebra (S × T) S := (RingHom.fst S T).toAlgebra
      have _ : IsLocalization.Away ((1 : S), (0 : T)) S := isLocalization_fst S T
      let eAlg := IsLocalization.algEquiv (Submonoid.powers ((1 : S), (0 : T)))
        (Localization.Away ((1 : S), (0 : T))) S
      let e : Localization.Away ((1 : S), (0 : T)) ≃+* S := eAlg.toRingEquiv
      have hcomp :
          (algebraMap (S × T) (Localization.Away ((1 : S), (0 : T)))).comp
              (algebraMap ℚ (S × T)) =
            e.symm.toRingHom.comp (algebraMap ℚ S) := by
        ext q
        apply e.injective
        change e (algebraMap (S × T) (Localization.Away ((1 : S), (0 : T)))
          (algebraMap ℚ (S × T) q)) = e (e.symm (algebraMap ℚ S q))
        rw [e.apply_symm_apply]
        exact eAlg.commutes (algebraMap ℚ (S × T) q)
      rw [hcomp]
      exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr inferInstance)
        (RingHom.Smooth.of_bijective e.symm.bijective)
    · let _ : Algebra (S × T) T := (RingHom.snd S T).toAlgebra
      have _ : IsLocalization.Away ((0 : S), (1 : T)) T := isLocalization_snd S T
      let eAlg := IsLocalization.algEquiv (Submonoid.powers ((0 : S), (1 : T)))
        (Localization.Away ((0 : S), (1 : T))) T
      let e : Localization.Away ((0 : S), (1 : T)) ≃+* T := eAlg.toRingEquiv
      have hcomp :
          (algebraMap (S × T) (Localization.Away ((0 : S), (1 : T)))).comp
              (algebraMap ℚ (S × T)) =
            e.symm.toRingHom.comp (algebraMap ℚ T) := by
        ext q
        apply e.injective
        change e (algebraMap (S × T) (Localization.Away ((0 : S), (1 : T)))
          (algebraMap ℚ (S × T) q)) = e (e.symm (algebraMap ℚ T q))
        rw [e.apply_symm_apply]
        exact eAlg.commutes (algebraMap ℚ (S × T) q)
      rw [hcomp]
      exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr inferInstance)
        (RingHom.Smooth.of_bijective e.symm.bijective)

private lemma smooth_mvPolynomial (n : ℕ) : Algebra.Smooth ℚ (MvPolynomial (Fin n) ℚ) :=
  ⟨inferInstance, inferInstance⟩

private lemma smooth_polynomial : Algebra.Smooth ℚ ℚ[X] := by
  have _ : Algebra.Smooth ℚ (MvPolynomial (Fin 1) ℚ) := smooth_mvPolynomial 1
  let f : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval (fun _ => Polynomial.X)
  let g : ℚ[X] →ₐ[ℚ] MvPolynomial (Fin 1) ℚ := Polynomial.aeval (MvPolynomial.X 0)
  have hfg : ∀ p, f (g p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a => simp [f, g, Polynomial.C_mul_X_pow_eq_monomial]
  have hgf : ∀ p, g (f p) = p := by
    intro p
    have : g.comp f = AlgHom.id ℚ (MvPolynomial (Fin 1) ℚ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      simp [f, g]
    exact DFunLike.congr_fun this p
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom f g (AlgHom.ext hfg) (AlgHom.ext hgf))

private lemma smooth_laurent :
    Algebra.Smooth ℚ (Localization.Away (Polynomial.X : ℚ[X])) := by
  have _ : Algebra.Smooth ℚ ℚ[X] := smooth_polynomial
  have _ : Algebra.Smooth ℚ[X] (Localization.Away (Polynomial.X : ℚ[X])) :=
    Algebra.Smooth.of_isLocalization_Away Polynomial.X
  exact Algebra.Smooth.comp ℚ ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))

private abbrev A := MvPolynomial (Fin 3) ℚ
private abbrev B := MvPolynomial (Fin 2) ℚ
private def C : Type := ℚ
private abbrev L := Localization.Away (Polynomial.X : ℚ[X])
private abbrev P := MvPolynomial (Fin 2) ℚ × L

private instance instCommRingC : CommRing C := inferInstanceAs (CommRing ℚ)
private instance instAlgebraQC : Algebra ℚ C := inferInstanceAs (Algebra ℚ ℚ)
private instance instNontrivialC : Nontrivial C := inferInstanceAs (Nontrivial ℚ)

private def equivC : C ≃ₐ[ℚ] ℚ := AlgEquiv.refl

private lemma smooth_C : Algebra.Smooth ℚ C :=
  letI : Algebra.Smooth ℚ ℚ := ⟨inferInstance, inferInstance⟩
  Algebra.Smooth.of_equiv equivC.symm

private noncomputable def rHom : B →ₐ[ℚ] A :=
  MvPolynomial.aeval ![MvPolynomial.X 1 * (MvPolynomial.X 1 * MvPolynomial.X 2 - 1),
    MvPolynomial.X 1 * MvPolynomial.X 0]

private noncomputable def sHom : A →ₐ[ℚ] B :=
  MvPolynomial.aeval ![MvPolynomial.X 1, 1, MvPolynomial.X 0 + 1]

private noncomputable def fHom : B →ₐ[ℚ] C :=
  equivC.symm.toAlgHom.comp (MvPolynomial.aeval ![0, 0])

private lemma sHom_comp_rHom : sHom.comp rHom = AlgHom.id ℚ B := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [rHom, sHom]

private lemma fHom_comp_ofId : fHom.comp (Algebra.ofId ℚ B) = AlgHom.id ℚ C := by
  ext

private lemma counterexample_aux
    [Algebra B A] [Algebra B C] [Algebra B P]
    [IsScalarTower ℚ B A] [IsScalarTower ℚ B C]
    [Algebra.Smooth ℚ A] [Algebra.Smooth ℚ B] [Algebra.Smooth ℚ C]
    (hBA : ∀ b : B, algebraMap B A b = rHom b)
    (hBC : ∀ b : B, algebraMap B C b = fHom b)
    (hBP : ∀ b : B, algebraMap B P b = algebraMap ℚ P (equivC (fHom b))) :
    ¬ (type_of% @OMA.S_mo_507953.main) := by
  intro hmain
  -- Forward map φ : A ⊗[B] C →ₐ[ℚ] P
  let xL : L := algebraMap ℚ[X] L Polynomial.X
  let xInv : L := IsLocalization.Away.invSelf (S := L) (Polynomial.X : ℚ[X])
  have hxL_mul_inv : xL * xInv = 1 := by
    dsimp [xL, xInv]
    exact IsLocalization.Away.mul_invSelf (S := L) (Polynomial.X : ℚ[X])
  let φ1Q : A →ₐ[ℚ] P :=
    MvPolynomial.aeval ![(MvPolynomial.X 0, (0 : L)), ((0 : MvPolynomial (Fin 2) ℚ), xL),
      (MvPolynomial.X 1, xInv)]
  have hφ1_comm : ∀ b : B, φ1Q (algebraMap B A b) = algebraMap B P b := by
    have hcomp : φ1Q.comp rHom = ((Algebra.ofId ℚ P).comp equivC.toAlgHom).comp fHom := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [rHom, φ1Q, fHom, equivC, Prod.ext_iff, hxL_mul_inv]
      · simp [rHom, φ1Q, fHom, equivC]
    intro b
    rw [hBA, hBP]
    exact DFunLike.congr_fun hcomp b
  let φ1 : A →ₐ[B] P :=
    { toRingHom := φ1Q.toRingHom
      commutes' := hφ1_comm }
  let φ2 : C →ₐ[B] P :=
    { toRingHom := (algebraMap ℚ P).comp equivC.toRingHom
      commutes' := fun b => by
        change algebraMap ℚ P (equivC (algebraMap B C b)) = algebraMap B P b
        rw [hBC, hBP] }
  let φB : (A ⊗[B] C) →ₐ[B] P := Algebra.TensorProduct.lift φ1 φ2 (fun _ _ => mul_comm _ _)
  let φ : (A ⊗[B] C) →ₐ[ℚ] P :=
    { toRingHom := φB.toRingHom
      commutes' := fun q => by
        change φB ((algebraMap ℚ A q) ⊗ₜ[B] (1 : C)) = algebraMap ℚ P q
        simp [φB, φ1, φ2, φ1Q] }
  -- Generators and idempotents in A ⊗[B] C
  let ι : A →ₐ[ℚ] (A ⊗[B] C) :=
    { toRingHom := (Algebra.TensorProduct.includeLeft (R := B) (S := B) (A := A) (B := C)).toRingHom
      commutes' := fun q => rfl }
  let Y : A ⊗[B] C := ι (MvPolynomial.X 0)
  let Z : A ⊗[B] C := ι (MvPolynomial.X 1)
  let T : A ⊗[B] C := ι (MvPolynomial.X 2)
  have hι_rHom : ∀ b : B, ι (rHom b) = (1 : A) ⊗ₜ[B] (fHom b) := by
    intro b
    change (rHom b) ⊗ₜ[B] (1 : C) = (1 : A) ⊗ₜ[B] (fHom b)
    have h1 : rHom b = b • (1 : A) := by
      rw [Algebra.smul_def, mul_one, hBA]
    have h2 : fHom b = b • (1 : C) := by
      rw [Algebra.smul_def, mul_one, hBC]
    rw [h1, TensorProduct.smul_tmul, ← h2]
  have hZ1 : Z * (Z * T - 1) = 0 := by
    have h := hι_rHom (MvPolynomial.X 0)
    have hr : rHom (MvPolynomial.X 0) =
        MvPolynomial.X 1 * (MvPolynomial.X 1 * MvPolynomial.X 2 - 1) := by
      simp [rHom]
    have hf : fHom (MvPolynomial.X 0) = 0 := by simp [fHom]
    rw [hr, hf, TensorProduct.tmul_zero] at h
    simpa [Z, T] using h
  have hZY : Z * Y = 0 := by
    have h := hι_rHom (MvPolynomial.X 1)
    have hr : rHom (MvPolynomial.X 1) = MvPolynomial.X 1 * MvPolynomial.X 0 := by
      simp [rHom]
    have hf : fHom (MvPolynomial.X 1) = 0 := by simp [fHom]
    rw [hr, hf, TensorProduct.tmul_zero] at h
    simpa [Z, Y] using h
  let e2 : A ⊗[B] C := Z * T
  let e1 : A ⊗[B] C := 1 - e2
  have he1_add_e2 : e1 + e2 = 1 := by dsimp [e1, e2]; ring
  have hZe1 : Z * e1 = 0 := by
    dsimp [e1, e2]
    linear_combination -hZ1
  have he1e2 : e1 * e2 = 0 := by
    calc e1 * e2 = (Z * e1) * T := by dsimp [e2]; ring
      _ = 0 := by rw [hZe1, zero_mul]
  have he1_sq : e1 * e1 = e1 := by
    calc e1 * e1 = e1 * (1 - e2) := rfl
      _ = e1 - e1 * e2 := by ring
      _ = e1 := by rw [he1e2, sub_zero]
  have he2_sq : e2 * e2 = e2 := by
    calc e2 * e2 = e2 * (1 - e1) := by dsimp [e1]; ring
      _ = e2 - e1 * e2 := by ring
      _ = e2 := by rw [he1e2, sub_zero]
  have hYe2 : Y * e2 = 0 := by
    calc Y * e2 = (Z * Y) * T := by dsimp [e2]; ring
      _ = 0 := by rw [hZY, zero_mul]
  have hYe1 : e1 * Y = Y := by
    calc e1 * Y = (1 - e2) * Y := rfl
      _ = Y - Y * e2 := by ring
      _ = Y := by rw [hYe2, sub_zero]
  have hZe2 : e2 * Z = Z := by
    calc e2 * Z = (1 - e1) * Z := by dsimp [e1]; ring
      _ = Z - Z * e1 := by ring
      _ = Z := by rw [hZe1, sub_zero]
  -- Backward map ψ : P →ₐ[ℚ] A ⊗[B] C
  let α : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] (A ⊗[B] C) := MvPolynomial.aeval ![Y, T]
  let β0 : ℚ[X] →ₐ[ℚ] (A ⊗[B] C) := Polynomial.aeval (e1 + Z)
  have hu : IsUnit (β0 Polynomial.X) := by
    rw [show β0 Polynomial.X = e1 + Z by simp [β0]]
    refine isUnit_iff_exists_inv.mpr ⟨e1 + T * e2, ?_⟩
    calc (e1 + Z) * (e1 + T * e2)
        = e1 * e1 + e1 * e2 * T + Z * e1 + e2 * e2 := by dsimp [e2]; ring
      _ = e1 + 0 + 0 + e2 := by rw [he1_sq, he1e2, zero_mul, hZe1, he2_sq]
      _ = 1 := by linear_combination he1_add_e2
  let βR : L →+* (A ⊗[B] C) := IsLocalization.Away.lift Polynomial.X (g := β0.toRingHom) hu
  have hβR_comm : ∀ q : ℚ, βR (algebraMap ℚ L q) = algebraMap ℚ (A ⊗[B] C) q := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] L q]
    change IsLocalization.Away.lift Polynomial.X (g := β0.toRingHom) hu
      (algebraMap ℚ[X] L (Polynomial.C q)) = _
    rw [IsLocalization.Away.lift_eq]
    simp [β0]
  let ψ : P →ₐ[ℚ] (A ⊗[B] C) :=
    { toFun := fun p => e1 * α p.1 + e2 * βR p.2
      map_one' := by
        change e1 * α 1 + e2 * βR 1 = 1
        rw [map_one, map_one, mul_one, mul_one, he1_add_e2]
      map_mul' := fun p q => by
        change e1 * α (p.1 * q.1) + e2 * βR (p.2 * q.2) =
          (e1 * α p.1 + e2 * βR p.2) * (e1 * α q.1 + e2 * βR q.2)
        rw [map_mul, map_mul]
        calc e1 * (α p.1 * α q.1) + e2 * (βR p.2 * βR q.2)
            = (e1 * e1) * (α p.1 * α q.1) + (e1 * e2) * (α p.1 * βR q.2 + βR p.2 * α q.1) +
                (e2 * e2) * (βR p.2 * βR q.2) := by
              rw [he1_sq, he2_sq, he1e2, zero_mul, add_zero]
          _ = (e1 * α p.1 + e2 * βR p.2) * (e1 * α q.1 + e2 * βR q.2) := by ring
      map_zero' := by simp
      map_add' := fun p q => by
        change e1 * α (p.1 + q.1) + e2 * βR (p.2 + q.2) =
          (e1 * α p.1 + e2 * βR p.2) + (e1 * α q.1 + e2 * βR q.2)
        rw [map_add, map_add]
        ring
      commutes' := fun q => by
        change e1 * α (algebraMap ℚ _ q) + e2 * βR (algebraMap ℚ L q) =
          algebraMap ℚ (A ⊗[B] C) q
        rw [α.commutes, hβR_comm]
        calc e1 * algebraMap ℚ (A ⊗[B] C) q + e2 * algebraMap ℚ (A ⊗[B] C) q
            = (e1 + e2) * algebraMap ℚ (A ⊗[B] C) q := by ring
          _ = algebraMap ℚ (A ⊗[B] C) q := by rw [he1_add_e2, one_mul] }
  -- Prove ψ (φ x) = x
  have hβR_xL : βR xL = e1 + Z := by
    have h := IsLocalization.Away.lift_eq (S := L) Polynomial.X hu (Polynomial.X : ℚ[X])
    simpa [βR, xL, β0] using h
  have hβR_xInv_e2 : e2 * βR xInv = e2 * T := by
    have hmul : (e1 + Z) * βR xInv = 1 := by
      rw [← hβR_xL, ← map_mul, hxL_mul_inv, map_one]
    have he2_eq : e2 * (e1 + Z) = e2 * Z := by
      calc e2 * (e1 + Z) = e1 * e2 + e2 * Z := by ring
        _ = e2 * Z := by rw [he1e2, zero_add]
    calc e2 * βR xInv
        = (e2 * e2) * βR xInv := by rw [he2_sq]
      _ = T * ((e2 * Z) * βR xInv) := by dsimp [e2]; ring
      _ = T * ((e2 * (e1 + Z)) * βR xInv) := by rw [← he2_eq]
      _ = T * (e2 * ((e1 + Z) * βR xInv)) := by ring
      _ = e2 * T := by rw [hmul, mul_one]; ring
  have hψφ_ι : (ψ.comp φ).comp ι = ι := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change ψ (φ Y) = Y
      have hφY : φ Y = (MvPolynomial.X 0, (0 : L)) := by
        simp [φ, φB, Y, ι, φ1, φ2, φ1Q]
      rw [hφY]
      change e1 * α (MvPolynomial.X 0) + e2 * βR 0 = Y
      simp [α, hYe1]
    · change ψ (φ Z) = Z
      have hφZ : φ Z = ((0 : MvPolynomial (Fin 2) ℚ), xL) := by
        simp [φ, φB, Z, ι, φ1, φ2, φ1Q]
      rw [hφZ]
      change e1 * α 0 + e2 * βR xL = Z
      rw [map_zero, mul_zero, zero_add, hβR_xL]
      calc e2 * (e1 + Z) = e1 * e2 + e2 * Z := by ring
        _ = Z := by rw [he1e2, zero_add, hZe2]
    · change ψ (φ T) = T
      have hφT : φ T = (MvPolynomial.X 1, xInv) := by
        simp [φ, φB, T, ι, φ1, φ2, φ1Q]
      rw [hφT]
      change e1 * α (MvPolynomial.X 1) + e2 * βR xInv = T
      have hα1 : α (MvPolynomial.X 1) = T := by simp [α]
      rw [hα1, hβR_xInv_e2]
      calc e1 * T + e2 * T = (e1 + e2) * T := by ring
        _ = T := by rw [he1_add_e2, one_mul]
  have hleft : ∀ x : A ⊗[B] C, ψ (φ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a c =>
      have ht : a ⊗ₜ[B] c = algebraMap ℚ (A ⊗[B] C) (equivC c) * ι a := by
        change a ⊗ₜ[B] c = (algebraMap ℚ A (equivC c) ⊗ₜ[B] (1 : C)) * (a ⊗ₜ[B] (1 : C))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          IsScalarTower.algebraMap_apply ℚ B A, ← Algebra.smul_def, TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply ℚ B C]
        rfl
      rw [ht, map_mul, map_mul, φ.commutes, ψ.commutes]
      congr 1
      exact DFunLike.congr_fun hψφ_ι a
  -- Prove φ (ψ p) = p
  have hφ_e2 : φ e2 = (0, 1) := by
    have hφZ : φ Z = ((0 : MvPolynomial (Fin 2) ℚ), xL) := by
      simp [φ, φB, Z, ι, φ1, φ2, φ1Q]
    have hφT : φ T = (MvPolynomial.X 1, xInv) := by
      simp [φ, φB, T, ι, φ1, φ2, φ1Q]
    change φ (Z * T) = (0, 1)
    rw [map_mul, hφZ, hφT]
    ext
    · simp
    · simpa using hxL_mul_inv
  have hφ_e1 : φ e1 = (1, 0) := by
    change φ (1 - e2) = (1, 0)
    rw [map_sub, map_one, hφ_e2]
    ext <;> simp
  have hφ_α_fst : ∀ p : MvPolynomial (Fin 2) ℚ, (φ (α p)).1 = p := by
    let h1 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      (AlgHom.fst ℚ (MvPolynomial (Fin 2) ℚ) L).comp (φ.comp α)
    have hid : h1 = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [h1, α, φ, φB, Y, T, ι, φ1, φ2, φ1Q]
    intro p
    exact DFunLike.congr_fun hid p
  have hφ_β_snd : ∀ q : L, (φ (βR q)).2 = q := by
    let h2 : L →+* L := (RingHom.snd (MvPolynomial (Fin 2) ℚ) L).comp (φ.toRingHom.comp βR)
    have hid : h2 = RingHom.id L := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : ℚ[X]))
      apply Polynomial.ringHom_ext
      · intro a
        change (φ (βR (algebraMap ℚ[X] L (Polynomial.C a)))).2 = algebraMap ℚ[X] L (Polynomial.C a)
        have hC : algebraMap ℚ[X] L (Polynomial.C a) = algebraMap ℚ L a := rfl
        rw [hC, hβR_comm, φ.commutes]
        rfl
      · change (φ (βR xL)).2 = xL
        rw [hβR_xL, map_add, hφ_e1]
        have hφZ : φ Z = ((0 : MvPolynomial (Fin 2) ℚ), xL) := by
          simp [φ, φB, Z, ι, φ1, φ2, φ1Q]
        rw [hφZ]
        simp
    intro q
    exact DFunLike.congr_fun hid q
  have hright : ∀ p : P, φ (ψ p) = p := by
    intro p
    change φ (e1 * α p.1 + e2 * βR p.2) = p
    rw [map_add, map_mul, map_mul, hφ_e1, hφ_e2]
    ext
    · simp [hφ_α_fst p.1]
    · simp [hφ_β_snd p.2]
  let e : (A ⊗[B] C) ≃ₐ[ℚ] P :=
    AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hright) (AlgHom.ext hleft)
  -- Smoothness and nontriviality of A ⊗[B] C
  have hsmoothP : Algebra.Smooth ℚ (A ⊗[B] C) := by
    have _ : Algebra.Smooth ℚ (MvPolynomial (Fin 2) ℚ) := smooth_mvPolynomial 2
    have _ : Algebra.Smooth ℚ L := smooth_laurent
    have _ : Algebra.Smooth ℚ P := smooth_prod (MvPolynomial (Fin 2) ℚ) L
    exact Algebra.Smooth.of_equiv e.symm
  have hntP : Nontrivial (A ⊗[B] C) := e.symm.injective.nontrivial
  -- Apply hmain to our counterexample
  have hs : sHom.comp (IsScalarTower.toAlgHom ℚ B A) = AlgHom.id ℚ B := by
    have hto : IsScalarTower.toAlgHom ℚ B A = rHom := AlgHom.ext hBA
    rw [hto]
    exact sHom_comp_rHom
  have hf : (IsScalarTower.toAlgHom ℚ B C).comp (Algebra.ofId ℚ B) = AlgHom.id ℚ C := by
    have hto : IsScalarTower.toAlgHom ℚ B C = fHom := AlgHom.ext hBC
    rw [hto]
    exact fHom_comp_ofId
  have hdim := hmain ℚ A B C
    ⟨sHom, hs⟩
    (Or.inl ⟨Algebra.ofId ℚ B, hf⟩)
    hsmoothP hntP
  -- Compute Krull dimensions: dim A = 3, dim B = 2, dim C = 0, dim (A ⊗[B] C) ≥ 2
  have hdimA : ringKrullDim A = 3 := by
    simp [A, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  have hdimB : ringKrullDim B = 2 := by
    simp [B, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  have hdimC : ringKrullDim C = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv equivC.toRingEquiv]
    exact ringKrullDim_eq_zero_of_field ℚ
  have hdimP_ge : (2 : WithBot ℕ∞) ≤ ringKrullDim (A ⊗[B] C) := by
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
    have hle := ringKrullDim_le_of_surjective (RingHom.fst (MvPolynomial (Fin 2) ℚ) L)
      Prod.fst_surjective
    simpa [hdimB] using hle
  rw [hdimA, hdimB, hdimC, add_zero] at hdim
  have h4 : (4 : WithBot ℕ∞) ≤ 3 := by
    calc (4 : WithBot ℕ∞) = 2 + 2 := by norm_num
      _ ≤ ringKrullDim (A ⊗[B] C) + 2 := by gcongr
      _ = 3 := hdim
  exact absurd h4 (by decide)

private lemma counterexample : ¬ (type_of% @OMA.S_mo_507953.main) := by
  let _ : Algebra B A := rHom.toRingHom.toAlgebra
  let _ : Algebra B C := fHom.toRingHom.toAlgebra
  let _ : Algebra B P := (((Algebra.ofId ℚ P).comp equivC.toAlgHom).comp fHom).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ B A :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ A q = rHom (algebraMap ℚ B q)
      simp
  have _ : IsScalarTower ℚ B C :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ C q = fHom (algebraMap ℚ B q)
      simp [fHom, equivC]
  have _ : Algebra.Smooth ℚ A := smooth_mvPolynomial 3
  have _ : Algebra.Smooth ℚ B := smooth_mvPolynomial 2
  have _ : Algebra.Smooth ℚ C := smooth_C
  exact counterexample_aux (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end Mo507953

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507953.main) := Mo507953.counterexample
