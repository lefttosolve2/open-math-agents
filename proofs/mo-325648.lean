import OMAStatements.S_mo_325648
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
The quadratic-cover counterexample in Jason Starr's comment on MathOverflow 325648.
We use the real and complex fields as the quadratic extension. On the punctured affine
line the two cover maps are given by t = u² and t = -v². Their fibre product has v/u
as a square root of -1, so it is the punctured affine line over the complex field.
-/

open Polynomial Algebra
open scoped TensorProduct

namespace OMA.S_mo_325648

private abbrev L (k : Type) [CommRing k] := LaurentPolynomial k

private noncomputable def tUnit (k : Type) [CommRing k] : (L k)ˣ :=
  (LaurentPolynomial.isUnit_T (R := k) 1).unit

@[simp] private theorem val_tUnit (k : Type) [CommRing k] :
    (tUnit k : L k) = LaurentPolynomial.T 1 :=
  (LaurentPolynomial.isUnit_T (R := k) 1).unit_spec

private theorem laurent_ext {R S : Type} [CommRing R] [CommRing S]
    {f g : L R →+* S}
    (hC : ∀ r, f (LaurentPolynomial.C r) = g (LaurentPolynomial.C r))
    (hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  have hT' : f (LaurentPolynomial.T (-1)) = g (LaurentPolynomial.T (-1)) := by
    have h : LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 = (1 : L R) := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    apply ((LaurentPolynomial.isUnit_T (R := R) 1).map f).mul_right_cancel
    calc
      _ = f (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := (map_mul _ _ _).symm
      _ = g (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by simp only [h, map_one]
      _ = _ := by rw [map_mul, ← hT]
  apply RingHom.ext
  intro p
  induction p using LaurentPolynomial.induction_on with
  | h_C a => exact hC a
  | h_add hp hq => simp [map_add, hp, hq]
  | h_C_mul_T n a h =>
      rw [LaurentPolynomial.T_add, ← mul_assoc]
      exact (map_mul f _ _).trans ((congrArg₂ (· * ·) h hT).trans (map_mul g _ _).symm)
  | h_C_mul_T_Z n a h =>
      rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc]
      exact (map_mul f _ _).trans ((congrArg₂ (· * ·) h hT').trans (map_mul g _ _).symm)

private noncomputable def laurentMap {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : L R →+* L S :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f) (tUnit S)

@[simp] private theorem laurentMap_C {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) : laurentMap f (LaurentPolynomial.C r) = LaurentPolynomial.C (f r) := by
  simp [laurentMap]

@[simp] private theorem laurentMap_T {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : laurentMap f (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 := by
  simp [laurentMap]

private noncomputable def liftTwo {R A B D : Type} [CommRing R] [CommRing A] [CommRing B]
    [CommRing D] [Algebra R A] [Algebra R B] [Algebra R D]
    (f : A →ₐ[R] D) (g : B →ₐ[R] D) : A ⊗[R] B →ₐ[R] D :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

private noncomputable def laurentBaseChange {k K : Type} [Field k] [Field K] [Algebra k K] :
    K ⊗[k] L k ≃+* L K :=
  (AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) k K).toRingEquiv

private noncomputable def evalAtOne (k : Type) [CommRing k] : L k →+* k :=
  LaurentPolynomial.eval₂ (RingHom.id k) 1

private theorem laurent_not_field (k : Type) [Field k] : ¬ IsField (L k) := by
  intro h
  have hne : LaurentPolynomial.T (R := k) 1 - 1 ≠ 0 := by
    intro hf
    have hh := congrArg (fun q : L k => q.coeff 1) hf
    rw [← LaurentPolynomial.T_zero] at hh
    have h1 : (1 : k) = 0 := by
      simpa only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_zero, Finsupp.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : 1 ≠ (0 : ℤ)), sub_zero, Finsupp.zero_apply] using hh
    exact one_ne_zero h1
  have h0 : evalAtOne k (LaurentPolynomial.T 1 - 1) = 0 := by simp [evalAtOne]
  obtain ⟨b, hb⟩ := h.mul_inv_cancel hne
  have hz := congrArg (evalAtOne k) hb
  rw [map_mul, h0, zero_mul, map_one] at hz
  exact zero_ne_one hz

private theorem laurent_curve (k : Type) [Field k] : NormalCurve k (L k) := by
  haveI : IsPrincipalIdealRing (L k) := ⟨fun I => by
    rw [← IsLocalization.map_under (S := L k) (Submonoid.powers (Polynomial.X : k[X])) I]
    rw [← (I.under k[X]).span_singleton_generator, Ideal.map_span, Set.image_singleton]
    exact ⟨_, rfl⟩⟩
  refine ⟨inferInstance, inferInstance, ?_, IsPrincipalIdealRing.ringKrullDim_eq_one _
    (laurent_not_field k), ?_⟩
  · infer_instance
  · intro K _ _
    let e := laurentBaseChange (k := k) (K := K)
    haveI : IsDomain (K ⊗[k] L k) := e.injective.isDomain e
    infer_instance

private abbrev R := L ℝ

private noncomputable def cover (ε : ℝˣ) : StandardEtalePair R where
  f := X ^ 2 - C (LaurentPolynomial.C (ε : ℝ) * LaurentPolynomial.T 1)
  monic_f := monic_X_pow_sub_C _ (by decide)
  g := X
  cond := by
    refine ⟨C (LaurentPolynomial.C (1 / 2 : ℝ)), 0, 1, ?_⟩
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_sq, mul_zero, add_zero, pow_one]
    have hc : (2 : R) * LaurentPolynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← map_ofNat LaurentPolynomial.C, ← map_mul]
      norm_num
    rw [mul_right_comm, ← map_mul, hc, map_one, one_mul]

private abbrev Cover (ε : ℝˣ) := (cover ε).Ring

private noncomputable local instance coverReal (ε : ℝˣ) : Algebra ℝ (Cover ε) :=
  ((algebraMap R (Cover ε)).comp LaurentPolynomial.C).toAlgebra

private local instance coverTower (ε : ℝˣ) : IsScalarTower ℝ R (Cover ε) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

private theorem cover_isUnit (ε : ℝˣ) : IsUnit (cover ε).X := by
  have h := (cover ε).hasMap_X.2
  have hg : (cover ε).g = (X : R[X]) := rfl
  rwa [hg, aeval_X] at h

private noncomputable def coverRootUnit (ε : ℝˣ) : (Cover ε)ˣ :=
  (cover_isUnit ε).unit

@[simp] private theorem val_coverRootUnit (ε : ℝˣ) :
    (coverRootUnit ε : Cover ε) = (cover ε).X :=
  IsUnit.unit_spec _

private theorem cover_square (ε : ℝˣ) :
    (cover ε).X ^ 2 = algebraMap R (Cover ε)
      (LaurentPolynomial.C (ε : ℝ) * LaurentPolynomial.T 1) := by
  have h := (cover ε).hasMap_X.1
  have hf : (cover ε).f = X ^ 2 - C (LaurentPolynomial.C (ε : ℝ) * LaurentPolynomial.T 1) := rfl
  rw [hf, map_sub, map_pow, aeval_X, aeval_C] at h
  exact sub_eq_zero.mp h

private noncomputable def coverMap (ε : ℝˣ) : R →+* R :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (Units.map (LaurentPolynomial.C (R := ℝ)).toMonoidHom (ε⁻¹) * tUnit ℝ ^ 2)

@[simp] private theorem coverMap_C (ε : ℝˣ) (r : ℝ) :
    coverMap ε (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  simp [coverMap]

@[simp] private theorem coverMap_T (ε : ℝˣ) :
    coverMap ε (LaurentPolynomial.T 1) =
      LaurentPolynomial.C (↑ε⁻¹ : ℝ) * LaurentPolynomial.T 1 ^ 2 := by
  rw [coverMap, LaurentPolynomial.eval₂_T, zpow_one]
  change LaurentPolynomial.C (↑ε⁻¹ : ℝ) * (tUnit ℝ : R) ^ 2 = _
  rw [val_tUnit]

private noncomputable def coverToLaurent (ε : ℝˣ) : Cover ε →+* R := by
  letI : Algebra R R := (coverMap ε).toAlgebra
  let v : R := LaurentPolynomial.T 1
  refine ((cover ε).lift v ⟨?_, ?_⟩).toRingHom
  · simp only [cover, map_sub, map_pow, aeval_X, aeval_C]
    change v ^ 2 - coverMap ε (LaurentPolynomial.C (ε : ℝ) * LaurentPolynomial.T 1) = 0
    rw [map_mul, coverMap_C, coverMap_T, ← mul_assoc, ← map_mul]
    rw [Units.mul_inv, map_one, one_mul, sub_self]
  · simpa only [cover, aeval_X] using LaurentPolynomial.isUnit_T (R := ℝ) 1

@[simp] private theorem coverToLaurent_root (ε : ℝˣ) :
    coverToLaurent ε (cover ε).X = LaurentPolynomial.T 1 := by
  letI : Algebra R R := (coverMap ε).toAlgebra
  exact (cover ε).lift_X (LaurentPolynomial.T 1) _

@[simp] private theorem coverToLaurent_base (ε : ℝˣ) (a : R) :
    coverToLaurent ε (algebraMap R (Cover ε) a) = coverMap ε a := by
  letI : Algebra R R := (coverMap ε).toAlgebra
  exact ((cover ε).lift (LaurentPolynomial.T 1) _).commutes a

private noncomputable def laurentToCover (ε : ℝˣ) : R →+* Cover ε :=
  LaurentPolynomial.eval₂ (algebraMap ℝ (Cover ε)) (coverRootUnit ε)

@[simp] private theorem laurentToCover_base (ε : ℝˣ) (a : R) :
    laurentToCover ε (coverMap ε a) = algebraMap R (Cover ε) a := by
  have hh : (laurentToCover ε).comp (coverMap ε) = algebraMap R (Cover ε) := by
    apply laurent_ext
    · intro r
      simp [laurentToCover, IsScalarTower.algebraMap_apply ℝ R (Cover ε),
        LaurentPolynomial.algebraMap_apply]
    · simp [laurentToCover, cover_square, ← map_mul, IsScalarTower.algebraMap_apply ℝ R (Cover ε),
        LaurentPolynomial.algebraMap_apply, ← mul_assoc]
  exact congrArg (fun f : R →+* Cover ε => f a) hh

private noncomputable def coverEquiv (ε : ℝˣ) : Cover ε ≃ₐ[ℝ] R := by
  let F := coverToLaurent ε
  let G := laurentToCover ε
  have hFG : F.comp G = RingHom.id R := by
    apply laurent_ext
    · intro r
      simp [F, G, laurentToCover, IsScalarTower.algebraMap_apply ℝ R (Cover ε),
        LaurentPolynomial.algebraMap_apply]
    · simp [F, G, laurentToCover]
  have hGF : G.comp F = RingHom.id (Cover ε) := by
    let H : Cover ε →ₐ[R] Cover ε :=
      { G.comp F with commutes' := fun a => by simp [F, G] }
    have hH : H = AlgHom.id R (Cover ε) := by
      apply (cover ε).hom_ext
      simp [H, F, G, laurentToCover]
    exact congrArg AlgHom.toRingHom hH
  refine { toRingEquiv := RingEquiv.ofRingHom F G hFG hGF, commutes' := ?_ }
  intro r
  change F (algebraMap ℝ (Cover ε) r) = algebraMap ℝ R r
  simp [F, IsScalarTower.algebraMap_apply ℝ R (Cover ε), LaurentPolynomial.algebraMap_apply]

private noncomputable local instance : Algebra ℝ ℂ := Complex.ofRealHom.toAlgebra

private noncomputable def complexEval {S : Type} [CommRing S] [Algebra ℝ S]
    (i : S) (hi : i ^ 2 = -1) : ℂ →ₐ[ℝ] S where
  toFun z := algebraMap ℝ S z.re + algebraMap ℝ S z.im * i
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp [Complex.add_re, Complex.add_im]; ring
  map_mul' z w := by
    simp only [Complex.mul_re, Complex.mul_im, map_sub, map_add, map_mul]
    linear_combination (norm := ring) -(algebraMap ℝ S z.im * algebraMap ℝ S w.im) * hi
  commutes' r := by
    change algebraMap ℝ S ((r : ℂ).re) + algebraMap ℝ S ((r : ℂ).im) * i = _
    simp

@[simp] private theorem complexEval_I {S : Type} [CommRing S] [Algebra ℝ S]
    (i : S) (hi : i ^ 2 = -1) : complexEval i hi Complex.I = i := by
  simp [complexEval]

private noncomputable abbrev B := Cover (1 : ℝˣ)
private noncomputable abbrev D := Cover (-1 : ℝˣ)
private noncomputable abbrev W := B ⊗[R] D

private noncomputable def leftCover : B →ₐ[R] W := Algebra.TensorProduct.includeLeft
private noncomputable def rightCover : D →ₐ[R] W := Algebra.TensorProduct.includeRight

private noncomputable def uUnit : Wˣ := Units.map leftCover.toRingHom (coverRootUnit 1)
private noncomputable def vUnit : Wˣ := Units.map rightCover.toRingHom (coverRootUnit (-1))

@[simp] private theorem val_uUnit : (uUnit : W) = leftCover (cover 1).X := by simp [uUnit]
@[simp] private theorem val_vUnit : (vUnit : W) = rightCover (cover (-1)).X := by simp [vUnit]

private theorem u_square : (uUnit : W) ^ 2 = algebraMap R W (LaurentPolynomial.T 1) := by
  rw [val_uUnit, ← map_pow, cover_square, AlgHom.commutes]
  simp

private theorem v_square : (vUnit : W) ^ 2 = -algebraMap R W (LaurentPolynomial.T 1) := by
  rw [val_vUnit, ← map_pow, cover_square, AlgHom.commutes]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul]

private noncomputable def j : W := (vUnit * uUnit⁻¹ : Wˣ)

private theorem j_square : j ^ 2 = -1 := by
  change ((vUnit : W) * (↑(uUnit⁻¹) : W)) ^ 2 = -1
  rw [mul_pow, v_square, ← u_square, neg_mul]
  rw [← mul_pow, Units.mul_inv, one_pow]

private noncomputable def toComplexStructure : R →+* L ℂ :=
  (laurentMap Complex.ofRealHom).comp (coverMap 1)

private noncomputable local instance : Algebra R (L ℂ) := toComplexStructure.toAlgebra

private theorem toComplexStructure_C (r : ℝ) :
    toComplexStructure (LaurentPolynomial.C r) = LaurentPolynomial.C (r : ℂ) := by
  simp [toComplexStructure]

private theorem toComplexStructure_T :
    toComplexStructure (LaurentPolynomial.T 1) = (LaurentPolynomial.T (R := ℂ) 1) ^ 2 := by
  simp only [toComplexStructure, RingHom.comp_apply, coverMap_T, inv_one, Units.val_one,
    map_one, one_mul, map_pow, laurentMap_T]

private local instance : IsScalarTower ℝ R (L ℂ) :=
  IsScalarTower.of_algebraMap_eq (fun r => by
    change LaurentPolynomial.C (r : ℂ) = toComplexStructure (LaurentPolynomial.C r)
    rw [toComplexStructure_C])

private noncomputable def lToComplex : B →ₐ[R] L ℂ := by
  refine (cover 1).lift (LaurentPolynomial.T 1) ⟨?_, ?_⟩
  · simp only [cover, map_sub, map_pow, aeval_X, aeval_C]
    change (LaurentPolynomial.T (R := ℂ) 1) ^ 2 -
      toComplexStructure (LaurentPolynomial.C ((1 : ℝˣ) : ℝ) * LaurentPolynomial.T 1) = 0
    simp only [Units.val_one, map_one, one_mul, toComplexStructure_T, sub_self]
  · simpa only [cover, aeval_X] using LaurentPolynomial.isUnit_T (R := ℂ) 1

private noncomputable def rToComplex : D →ₐ[R] L ℂ := by
  refine (cover (-1)).lift (LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1) ⟨?_, ?_⟩
  · simp only [cover, map_sub, map_pow, aeval_X, aeval_C]
    change (LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1) ^ 2 -
      toComplexStructure (LaurentPolynomial.C ((-1 : ℝˣ) : ℝ) * LaurentPolynomial.T 1) = 0
    rw [mul_pow, ← map_pow, Complex.I_sq]
    simp only [Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul,
      toComplexStructure_T, sub_self]
  · simpa only [cover, aeval_X] using
      (Complex.I_ne_zero.isUnit.map LaurentPolynomial.C).mul
        (LaurentPolynomial.isUnit_T (R := ℂ) 1)

private noncomputable def toComplex : W →ₐ[R] L ℂ := liftTwo lToComplex rToComplex

@[simp] private theorem toComplex_left (x : B) : toComplex (leftCover x) = lToComplex x := by
  simp [toComplex, liftTwo, leftCover]

@[simp] private theorem toComplex_right (x : D) : toComplex (rightCover x) = rToComplex x := by
  simp [toComplex, liftTwo, rightCover]

@[simp] private theorem toComplex_u : toComplex (uUnit : W) = LaurentPolynomial.T 1 := by
  rw [val_uUnit, toComplex_left]
  exact (cover 1).lift_X (LaurentPolynomial.T 1) _

@[simp] private theorem toComplex_v : toComplex (vUnit : W) =
    LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1 := by
  rw [val_vUnit, toComplex_right]
  exact (cover (-1)).lift_X (LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1) _

@[simp] private theorem toComplex_j : toComplex j = LaurentPolynomial.C Complex.I := by
  apply (LaurentPolynomial.isUnit_T (R := ℂ) 1).mul_right_cancel
  have h : j * (uUnit : W) = (vUnit : W) := by
    change (↑((vUnit * uUnit⁻¹) * uUnit) : W) = (vUnit : W)
    simp
  simpa only [map_mul, toComplex_u, toComplex_v] using congrArg toComplex h

private noncomputable def fromComplex : L ℂ →+* W :=
  LaurentPolynomial.eval₂ (complexEval j j_square).toRingHom uUnit

private theorem fromComplex_base (a : R) :
    fromComplex (toComplexStructure a) = algebraMap R W a := by
  have hh : fromComplex.comp toComplexStructure = algebraMap R W := by
    apply laurent_ext
    · intro r
      rw [RingHom.comp_apply, toComplexStructure_C, fromComplex, LaurentPolynomial.eval₂_C]
      exact (complexEval j j_square).commutes r
    · rw [RingHom.comp_apply, toComplexStructure_T, map_pow, fromComplex,
        LaurentPolynomial.eval₂_T, zpow_one, u_square]
  exact congrArg (fun f : R →+* W => f a) hh

private noncomputable def pullbackEquiv : W ≃ₐ[ℝ] L ℂ := by
  let G : L ℂ →ₐ[R] W := { fromComplex with commutes' := fromComplex_base }
  have hFG : toComplex.toRingHom.comp fromComplex = RingHom.id (L ℂ) := by
    apply laurent_ext
    · intro z
      simp only [RingHom.comp_apply, RingHom.id_apply, fromComplex, LaurentPolynomial.eval₂_C]
      calc
        _ = LaurentPolynomial.C ((z.re : ℂ) + z.im * Complex.I) := by
          change toComplex (algebraMap ℝ W z.re + algebraMap ℝ W z.im * j) = _
          have hs (r : ℝ) : toComplex (algebraMap ℝ W r) = LaurentPolynomial.C (r : ℂ) :=
            (toComplex.restrictScalars ℝ).commutes r
          simp only [map_add, map_mul, hs, toComplex_j]
        _ = LaurentPolynomial.C z := congrArg LaurentPolynomial.C (Complex.re_add_im z)
    · rw [RingHom.comp_apply, fromComplex, LaurentPolynomial.eval₂_T, zpow_one]
      exact toComplex_u
  have hGF : fromComplex.comp toComplex.toRingHom = RingHom.id W := by
    have h : G.comp toComplex = AlgHom.id R W := by
      apply Algebra.TensorProduct.ext
      · apply (cover 1).hom_ext
        change fromComplex (toComplex ((uUnit : W))) = (uUnit : W)
        rw [toComplex_u, fromComplex, LaurentPolynomial.eval₂_T, zpow_one]
      · apply (cover (-1)).hom_ext
        change fromComplex (toComplex ((vUnit : W))) = (vUnit : W)
        have hv : j * (uUnit : W) = (vUnit : W) := by
          change (↑((vUnit * uUnit⁻¹) * uUnit) : W) = (vUnit : W)
          simp
        rw [toComplex_v, map_mul, fromComplex, LaurentPolynomial.eval₂_C,
          LaurentPolynomial.eval₂_T, zpow_one]
        change complexEval j j_square Complex.I * (uUnit : W) = (vUnit : W)
        rwa [complexEval_I]
    exact congrArg AlgHom.toRingHom h
  exact { RingEquiv.ofRingHom toComplex.toRingHom fromComplex hFG hGF with
    commutes' := (toComplex.restrictScalars ℝ).commutes }

private theorem cover_curve (ε : ℝˣ) : NormalCurve ℝ (Cover ε) := by
  let e := coverEquiv ε
  obtain ⟨_, hclosed, hfinite, hdim, _⟩ := laurent_curve ℝ
  haveI : IsIntegrallyClosed R := hclosed
  refine ⟨e.injective.isDomain e, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv,
    hfinite.equiv e.symm, e.toRingEquiv.ringKrullDim.trans hdim, ?_⟩
  intro K _ _
  let h : K ⊗[ℝ] Cover ε ≃ₐ[ℝ] K ⊗[ℝ] R :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[ℝ] K) e
  let f := laurentBaseChange (k := ℝ) (K := K)
  haveI : IsDomain (K ⊗[ℝ] R) := f.injective.isDomain f
  haveI : IsDomain (K ⊗[ℝ] Cover ε) := h.injective.isDomain h
  infer_instance

private theorem pullback_not_geometric : ¬ GeometricallyIrreducible ℝ W := by
  intro h
  let a : ℂ ⊗[ℝ] W := Algebra.TensorProduct.includeLeft (R := ℝ) (S := ℝ) (B := W) Complex.I
  let b : ℂ ⊗[ℝ] W := Algebra.TensorProduct.includeRight j
  have ha : a ^ 2 = -1 := by
    dsimp only [a]
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hb : b ^ 2 = -1 := by
    dsimp only [b]
    rw [← map_pow, j_square, map_neg, map_one]
  have hp : (nilradical (ℂ ⊗[ℝ] W)).IsPrime :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp (h ℂ)
  have hprod : (a + b) * (a - b) = 0 := by linear_combination ha - hb
  have hab := hp.mem_or_mem (show (a + b) * (a - b) ∈ nilradical _ by simp [hprod])
  let ev : L ℂ →ₐ[ℝ] ℂ :=
    { toRingHom := evalAtOne ℂ, commutes' := fun r => by
        change evalAtOne ℂ (LaurentPolynomial.C (r : ℂ)) = (r : ℂ)
        simp only [evalAtOne, LaurentPolynomial.eval₂_C, RingHom.id_apply] }
  let q := ev.comp pullbackEquiv.toAlgHom
  have hq : q j = Complex.I := by
    change ev (toComplex j) = Complex.I
    rw [toComplex_j]
    simp [ev, evalAtOne]
  have htwo : Complex.I + Complex.I ≠ 0 := by
    intro hzero
    have hIm := congrArg Complex.im hzero
    norm_num [Complex.add_im] at hIm
  rcases hab with hp' | hp'
  · let p := liftTwo (AlgHom.id ℝ ℂ) q
    have hnil := ((mem_nilradical.mp hp').map p).eq_zero
    apply htwo
    simp [p, a, b, liftTwo, hq] at hnil
  · let p := liftTwo (complexEval (-Complex.I) (by rw [neg_sq, Complex.I_sq])) q
    have hnil := ((mem_nilradical.mp hp').map p).eq_zero
    have hzero : -Complex.I - Complex.I = 0 := by
      simpa [p, a, b, liftTwo, hq] using hnil
    exact htwo (by linear_combination -hzero)

private theorem counterexample : type_of% @OMA.S_mo_325648.main := by
  haveI : IsDomain W := pullbackEquiv.injective.isDomain pullbackEquiv
  exact ⟨ℝ, R, B, D, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, laurent_curve ℝ, cover_curve 1, cover_curve (-1),
    inferInstance, inferInstance, inferInstance, pullback_not_geometric⟩

end OMA.S_mo_325648

theorem OMA.solution : type_of% @OMA.S_mo_325648.main :=
  OMA.S_mo_325648.counterexample
