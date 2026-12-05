import OMAStatements.S_mo_496157
import Mathlib

namespace CubicNormCounterexample

universe u

open Polynomial NumberField
open scoped NumberField

-- The three conjugates are obtained by polynomial expressions in the adjoined root.
private noncomputable def integralPolynomial : ℤ[X] := X ^ 3 + X ^ 2 - C 2 * X - 1

private lemma integralDegree : integralPolynomial.natDegree = 3 := by
  unfold integralPolynomial
  compute_degree <;> norm_num

private lemma integralMonic : integralPolynomial.Monic := by
  rw [Monic, leadingCoeff, integralDegree]
  norm_num [integralPolynomial, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]

private noncomputable def polynomial : ℚ[X] := integralPolynomial.map (algebraMap ℤ ℚ)

private lemma polynomialMonic : polynomial.Monic := integralMonic.map _

private lemma polynomialDegree : polynomial.natDegree = 3 := by
  rw [polynomial, integralMonic.natDegree_map, integralDegree]

private lemma polynomialIrreducible : Irreducible polynomial := by
  let p : (ZMod 2)[X] := integralPolynomial.map (Int.castRingHom (ZMod 2))
  have hp : p.natDegree = 3 := (integralMonic.natDegree_map _).trans integralDegree
  have hirr : Irreducible p := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hp]; decide)
    intro x
    have hx : x = 0 ∨ x = 1 := by decide +revert
    rcases hx with rfl | rfl <;>
      simp [p, integralPolynomial, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    decide
  exact (integralMonic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (Polynomial.Monic.irreducible_of_irreducible_map _ integralPolynomial integralMonic hirr)

private abbrev K := AdjoinRoot polynomial

private instance : Fact (Irreducible polynomial) := ⟨polynomialIrreducible⟩

private noncomputable def theta : K := AdjoinRoot.root polynomial

private noncomputable def powerBasis : PowerBasis ℚ K := AdjoinRoot.powerBasis' polynomialMonic

private instance : NumberField K where
  to_finiteDimensional := powerBasis.finite

private lemma fieldDegree : Module.finrank ℚ K = 3 := by
  exact powerBasis.finrank.trans polynomialDegree

private lemma thetaRelation : theta ^ 3 + theta ^ 2 - 2 * theta - 1 = 0 := by
  have h : aeval theta polynomial = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa [polynomial, integralPolynomial, map_sub, map_add, map_pow, map_mul, map_ofNat] using h

private lemma thetaIntegral : IsIntegral ℤ theta := by
  refine ⟨integralPolynomial, integralMonic, ?_⟩
  simpa [integralPolynomial, map_sub, map_add, map_pow, map_mul, map_ofNat] using thetaRelation

private noncomputable def integralTheta : 𝓞 K := ⟨theta, thetaIntegral⟩

private lemma splitPolynomial : (polynomial.map (algebraMap ℚ K)).Splits := by
  let b : K := theta ^ 2 - 2
  let c : K := 1 - theta - theta ^ 2
  have h₁ : theta + b + c = -1 := by dsimp [b,c]; ring
  have h₂ : theta * b + theta * c + b * c = -2 := by
    dsimp [b,c]
    linear_combination -theta * thetaRelation
  have h₃ : theta * b * c = 1 := by
    dsimp [b,c]
    linear_combination (1 - theta ^ 2) * thetaRelation
  have hfac : polynomial.map (algebraMap ℚ K) = (X - C theta) * (X - C b) * (X - C c) := by
    calc
      _ = X ^ 3 - C (theta + b + c) * X ^ 2 + C (theta * b + theta * c + b * c) * X - C (theta * b * c) := by
        rw [h₁, h₂, h₃]
        norm_num [polynomial, integralPolynomial, map_sub, map_add, map_pow, map_mul, Polynomial.map_map]
        simp only [map_ofNat]
        ring
      _ = _ := by simp only [map_add, map_mul]; ring
  rw [hfac]
  exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

private instance : IsGalois ℚ K := by
  let : IsSplittingField ℚ K polynomial :=
    ⟨splitPolynomial, by
      apply top_unique
      have hroot : theta ∈ polynomial.rootSet K :=
        polynomialMonic.mem_rootSet.mpr ((AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self)
      calc
        ⊤ = Algebra.adjoin ℚ ({theta} : Set K) := (AdjoinRoot.adjoinRoot_eq_top (f := polynomial)).symm
        _ ≤ _ := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hroot)⟩
  exact IsGalois.of_separable_splitting_field polynomialIrreducible.separable

private noncomputable def fieldBasis : Module.Basis (Fin 3) ℚ K :=
  powerBasis.basis.reindex (finCongr polynomialDegree)

private lemma fieldBasisApply (i : Fin 3) : fieldBasis i = theta ^ i.val := by
  rw [fieldBasis, Module.Basis.reindex_apply, powerBasis.basis_eq_pow]
  rfl

-- Multiplication by the root in the power basis gives the trace and norm computations.
private lemma thetaMatrix : Algebra.leftMulMatrix fieldBasis theta = !![0, 0, 1; 1, 0, 2; 0, 1, -1] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have column (j : Fin 3) : theta * fieldBasis j =
      ∑ k, (!![0, 0, 1; 1, 0, 2; 0, 1, -1] : Matrix (Fin 3) (Fin 3) ℚ) k j • fieldBasis k := by
    simp only [Fin.sum_univ_three, fieldBasisApply]
    fin_cases j
    · change theta * theta ^ 0 = (0 : ℚ) • theta ^ 0 + (1 : ℚ) • theta ^ 1 + (0 : ℚ) • theta ^ 2
      simp
    · change theta * theta ^ 1 = (0 : ℚ) • theta ^ 0 + (0 : ℚ) • theta ^ 1 + (1 : ℚ) • theta ^ 2
      simp [pow_two]
    · change theta * theta ^ 2 = (1 : ℚ) • theta ^ 0 + (2 : ℚ) • theta ^ 1 + (-1 : ℚ) • theta ^ 2
      simp [Algebra.smul_def]
      linear_combination thetaRelation
  rw [column]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma thetaTrace : Algebra.trace ℤ (𝓞 K) integralTheta = -1 := by
  have h := Algebra.coe_trace_int integralTheta
  change (Algebra.trace ℤ (𝓞 K) integralTheta : ℚ) = Algebra.trace ℚ K theta at h
  rw [Algebra.trace_eq_matrix_trace fieldBasis, thetaMatrix] at h
  rw [Matrix.trace, Fin.sum_univ_three] at h
  change (Algebra.trace ℤ (𝓞 K) integralTheta : ℚ) = 0 + 0 + (-1) at h
  exact_mod_cast h

private lemma shiftedNorm : Algebra.norm ℚ (1 + (3 : ℤ) • theta) = 7 := by
  rw [Algebra.norm_eq_matrix_det fieldBasis, map_add, map_one, map_zsmul, thetaMatrix]
  have hmat : (1 : Matrix (Fin 3) (Fin 3) ℚ) +
      (3 : ℤ) • !![0, 0, 1; 1, 0, 2; 0, 1, -1] = !![1, 0, 3; 3, 1, 6; 0, 3, -2] := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.mk.injEq, Matrix.cons_val_zero', Matrix.cons_val_succ', zsmul_eq_mul]
  rw [hmat, Matrix.det_fin_three]
  change (1 : ℚ) * 1 * (-2) - 1 * 6 * 3 - 0 * 3 * (-2) + 0 * 6 * 0 + 3 * 3 * 3 - 3 * 1 * 0 = 7
  norm_num

private lemma basisStartingWithOne :
    ∃ b : Module.Basis (Fin 3) ℤ (𝓞 K), b 0 = 1 := by
  classical
  -- The integral trace gives a retraction onto the copy of ℤ generated by 1.
  let f : 𝓞 K →ₗ[ℤ] ℤ :=
    -((Algebra.trace ℤ (𝓞 K)).comp ((Algebra.lmul ℤ (𝓞 K)) integralTheta))
  have hf : f 1 = 1 := by
    change -(Algebra.trace ℤ (𝓞 K) (integralTheta * 1)) = 1
    rw [mul_one, thetaTrace, neg_neg]
  let E : 𝓞 K ≃ₗ[ℤ] ℤ × LinearMap.ker f :=
    { toFun := fun x => (f x, ⟨x - f x • 1, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hf]
        simp⟩)
      invFun := fun p => p.1 • 1 + p.2.val
      left_inv := by intro x; simp
      right_inv := by
        rintro ⟨n, y⟩
        have hy : f y.val = 0 := y.property
        have hn : f (n • 1) = n := by rw [map_smul, hf]; simp
        apply Prod.ext
        · change f (n • 1 + y.val) = n
          rw [map_add, hn, hy, add_zero]
        · apply Subtype.ext
          change n • 1 + y.val - f (n • 1 + y.val) • 1 = y.val
          rw [map_add, hn, hy, add_zero]
          abel
      map_add' := by
        intro x y
        apply Prod.ext
        · exact map_add f x y
        · apply Subtype.ext
          change x + y - f (x + y) • 1 = (x - f x • 1) + (y - f y • 1)
          rw [map_add, add_smul]
          abel
      map_smul' := by
        intro n x
        apply Prod.ext
        · exact map_smul f n x
        · apply Subtype.ext
          change n • x - f (n • x) • 1 = n • (x - f x • 1)
          rw [map_smul, smul_sub, smul_smul]
          rfl }
  let bker := Module.Free.chooseBasis ℤ (LinearMap.ker f)
  let B := ((Module.Basis.singleton Unit ℤ).prod bker).map E.symm
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ (LinearMap.ker f))
  have Bcard : Fintype.card (Unit ⊕ Module.Free.ChooseBasisIndex ℤ (LinearMap.ker f)) =
      Fintype.card (Fin 3) := by
    rw [← Module.finrank_eq_card_basis B, RingOfIntegers.rank, fieldDegree, Fintype.card_fin]
  let e := Fintype.equivOfCardEq Bcard
  let i : Unit ⊕ Module.Free.ChooseBasisIndex ℤ (LinearMap.ker f) := Sum.inl ()
  let r := e.trans (Equiv.swap (e i) 0)
  have hr : r i = 0 := by simp [r]
  refine ⟨B.reindex r, ?_⟩
  rw [Module.Basis.reindex_apply, ← hr, r.symm_apply_apply]
  have hp : (Module.Basis.singleton Unit ℤ).prod bker i = (1, 0) := by
    ext <;> simp [i]
  simp [B, hp, E]

private lemma cubeShift (x y : ℤ) : (x + 3 * y) ^ 3 ≡ x ^ 3 [ZMOD 9] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-(x ^ 2 * y + 3 * x * y ^ 2 + 3 * y ^ 3), by ring⟩

-- Cube terms and terms whose coefficients are divisible by three both preserve residues.
private lemma cubicShift (a b : ℤ) (x y : Fin 3 → ℤ) :
    OMA.S_mo_496157.cubic a b (x + (3 : ℤ) • y) ≡ OMA.S_mo_496157.cubic a b x [ZMOD 9] := by
  have h (i : Fin 3) : x i + 3 * y i ≡ x i [ZMOD 3] :=
    Int.modEq_iff_dvd.mpr ⟨-y i, by ring⟩
  have h3 {u v : ℤ} (huv : u ≡ v [ZMOD 3]) : 3 * u ≡ 3 * v [ZMOD 9] := huv.mul_left'
  let c := a ^ 2 - a * b + b ^ 2
  have hquad := (((h 1).pow 2).sub ((h 1).mul (h 2))).add ((h 2).pow 2)
  have hST := (h3 (((h 1).pow 2).mul (h 2))).mul_left (a + b)
  have hTS := (h3 ((h 1).mul ((h 2).pow 2))).mul_left (2 * b - a)
  have hs (i : Fin 3) : (x + (3 : ℤ) • y) i = x i + 3 * y i := rfl
  simp only [OMA.S_mo_496157.cubic, hs]
  have hmiddle := h3 ((hquad.mul (h 0)).mul_left c)
  have hbottom := (((((cubeShift (x 1) (y 1)).mul_left (2 * a - b)).sub hST).add hTS).add
    ((cubeShift (x 2) (y 2)).mul_left (2 * a - b))).mul_left c
  convert (((cubeShift (x 0) (y 0)).neg.add hmiddle).add hbottom) using 1 <;> dsimp [c] <;> ring

private lemma noEquivalence (h : ∀ (K' : Type u) [Field K'] [NumberField K'] [IsGalois ℚ K'],
    Module.finrank ℚ K' = 3 → ∀ B : Module.Basis (Fin 3) ℤ (𝓞 K'), B 0 = 1 →
    ∃ a b : ℤ, ∃ T : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ),
      ∀ x, OMA.S_mo_496157.normForm B x = (OMA.S_mo_496157.cubic a b (T x) : ℚ)) : False := by
  let K' := ULift.{u} K
  let e : K ≃ₐ[ℚ] K' := ULift.ringEquiv.symm.toRatAlgEquiv
  let : NumberField K' :=
    { to_charZero := ⟨fun n m hnm => by
        simpa only [map_natCast, Nat.cast_inj] using congrArg e.symm hnm⟩
      to_finiteDimensional := Module.Finite.equiv e.toLinearEquiv }
  let : IsGalois ℚ K' := e.transfer_galois.mp inferInstance
  let E := (RingOfIntegers.mapRingEquiv e.toRingEquiv).toIntAlgEquiv.toLinearEquiv
  obtain ⟨B, hB⟩ := basisStartingWithOne
  let B' := B.map E
  have hB' : B' 0 = 1 := by simp [B', E, hB]
  have hdeg : Module.finrank ℚ K' = 3 := e.toLinearEquiv.finrank_eq.symm.trans fieldDegree
  obtain ⟨a, b, T, hT⟩ := h K' hdeg B' hB'
  let x : Fin 3 → ℤ := B.equivFun 1
  let y : Fin 3 → ℤ := B.equivFun integralTheta
  have hnorm (v : Fin 3 → ℤ) : OMA.S_mo_496157.normForm B' v = OMA.S_mo_496157.normForm B v := by
    unfold OMA.S_mo_496157.normForm
    rw [show B' = B.map E from rfl, Module.Basis.map_equivFun, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
    exact Algebra.norm_eq_of_algEquiv e _
  have hx : OMA.S_mo_496157.normForm B' x = 1 := by
    rw [hnorm, OMA.S_mo_496157.normForm]
    simp only [x, LinearEquiv.symm_apply_apply, map_one]
  have hy : OMA.S_mo_496157.normForm B' (x + (3 : ℤ) • y) = 7 := by
    rw [hnorm, OMA.S_mo_496157.normForm, map_add, map_zsmul]
    simp only [x, y, LinearEquiv.symm_apply_apply]
    change Algebra.norm ℚ ((algebraMap (𝓞 K) K) (1 + (3 : ℤ) • integralTheta)) = 7
    rw [map_add, map_one, map_zsmul]
    exact shiftedNorm
  have hx' : OMA.S_mo_496157.cubic a b (T x) = 1 := by
    exact_mod_cast (hT x).symm.trans hx
  have hy' : OMA.S_mo_496157.cubic a b (T (x + (3 : ℤ) • y)) = 7 := by
    exact_mod_cast (hT _).symm.trans hy
  rw [map_add, map_zsmul] at hy'
  have hc := cubicShift a b (T x) (T y)
  rw [hx', hy'] at hc
  norm_num [Int.ModEq] at hc

end CubicNormCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496157.main) :=
  CubicNormCounterexample.noEquivalence
