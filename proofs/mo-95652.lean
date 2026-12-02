import OMAStatements.S_mo_95652
import Mathlib

namespace OMA.W211

open Polynomial

abbrev K := AlgebraicClosure (ZMod 2)
abbrev A := Polynomial K
abbrev F := FractionRing (Polynomial K)
noncomputable abbrev W : WeierstrassCurve.Affine K := OMA.S_mo_95652.curve
abbrev R := W.CoordinateRing

lemma two_K : (2 : K) = 0 := CharTwo.two_eq_zero

lemma two_F : (2 : F) = 0 := by
  have : (2 : F) = algebraMap K F 2 := (map_ofNat _ 2).symm
  rw [this, two_K, map_zero]

noncomputable abbrev g : Polynomial F := W.polynomial.map (algebraMap A F)

lemma g_monic : g.Monic := W.monic_polynomial.map _

lemma g_irr : Irreducible g :=
  (W.monic_polynomial.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := F)).mp W.irreducible_polynomial

instance : Fact (Irreducible g) := ⟨g_irr⟩

abbrev L := AdjoinRoot g

lemma two_FX : (2 : F[X]) = 0 := by
  rw [← map_ofNat C 2, two_F, C_0]

lemma g_deriv : derivative g = 1 := by
  simp [g, WeierstrassCurve.Affine.polynomial]
  rw [← C_pow, derivative_C, sub_zero, one_add_one_eq_two, two_FX, zero_mul, zero_add]

lemma g_ne : g ≠ 0 := g_monic.ne_zero

noncomputable abbrev pb : PowerBasis F L := AdjoinRoot.powerBasis g_ne

lemma pb_dim : pb.dim = 2 := by
  rw [AdjoinRoot.powerBasis_dim, g, W.monic_polynomial.natDegree_map]
  exact W.natDegree_polynomial

lemma minpoly_root : minpoly F (AdjoinRoot.root g) = g := by
  rw [AdjoinRoot.minpoly_root g_ne, g_monic.leadingCoeff, inv_one, C_1, mul_one]

lemma sep_root : IsSeparable F (AdjoinRoot.root g) := by
  rw [IsSeparable, minpoly_root, separable_def, g_deriv]
  exact isCoprime_one_right

instance sepL : Algebra.IsSeparable F L := by
  rw [← separableClosure.eq_top_iff]
  have h1 : Algebra.adjoin F {AdjoinRoot.root g} ≤ (separableClosure F L).toSubalgebra := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact (mem_separableClosure_iff).mpr sep_root
  rw [AdjoinRoot.adjoinRoot_eq_top] at h1
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  exact h1 (Algebra.mem_top)

instance finL : FiniteDimensional F L := pb.finite

lemma eval_root : eval₂ (algebraMap A L) (AdjoinRoot.root g) W.polynomial = 0 := by
  rw [IsScalarTower.algebraMap_eq A F L, ← eval₂_map]
  exact AdjoinRoot.eval₂_root g

noncomputable def φ : R →+* L := AdjoinRoot.lift (algebraMap A L) (AdjoinRoot.root g) eval_root

noncomputable instance algRL : Algebra R L := φ.toAlgebra

instance : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq (fun x => by
  change _ = φ (AdjoinRoot.of _ x)
  simp [φ])

lemma discr_eq : Algebra.discr F pb.basis = -1 := by
  rw [Algebra.discr_powerBasis_eq_norm, AdjoinRoot.powerBasis_gen, minpoly_root, g_deriv,
    aeval_one, map_one, pb.finrank, pb_dim]
  norm_num

lemma root_int : IsIntegral A (AdjoinRoot.root g) :=
  ⟨W.polynomial, W.monic_polynomial, eval_root⟩

lemma φ_inj : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, q, rfl⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq x
  have h1 : φ (p • (1 : R) + q • WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X) =
      AdjoinRoot.mk g (C (algebraMap A F q) * X + C (algebraMap A F p)) := by
    simp [φ, Algebra.smul_def, WeierstrassCurve.Affine.CoordinateRing.mk]
    rw [IsScalarTower.algebraMap_apply A F L p, IsScalarTower.algebraMap_apply A F L q, add_comm]
    rfl
  rw [h1, AdjoinRoot.mk_eq_zero] at hx
  have h0 : C (algebraMap A F q) * X + C (algebraMap A F p) = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_degree_lt hx ?_
    refine lt_of_le_of_lt degree_linear_le ?_
    rw [degree_eq_natDegree g_ne, g, W.monic_polynomial.natDegree_map, W.natDegree_polynomial]
    exact WithBot.coe_lt_coe.mpr (by norm_num)
  have hp : algebraMap A F p = 0 := by
    have := congrArg (coeff · 0) h0
    simpa using this
  have hq : algebraMap A F q = 0 := by
    have := congrArg (coeff · 1) h0
    simpa using this
  rw [(IsFractionRing.injective A F).eq_iff.mp (hp.trans (map_zero _).symm),
    (IsFractionRing.injective A F).eq_iff.mp (hq.trans (map_zero _).symm)]
  simp

instance : Module.Finite A R := Module.Finite.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W)

instance icl : IsIntegralClosure R A L where
  algebraMap_injective := φ_inj
  isIntegral_iff := by
    intro z
    constructor
    · intro hz
      have hint : IsIntegral A pb.gen := by
        rw [AdjoinRoot.powerBasis_gen]; exact root_int
      have h := Algebra.discr_mul_isIntegral_mem_adjoin (R := A) (K := F) (L := L) (B := pb) hint hz
      rw [discr_eq, neg_one_smul] at h
      have h2 := neg_mem h
      rw [neg_neg, AdjoinRoot.powerBasis_gen] at h2
      have h3 : Algebra.adjoin A {AdjoinRoot.root g} ≤ (IsScalarTower.toAlgHom A R L).range := by
        rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X, by
          change φ _ = _
          simp [φ, WeierstrassCurve.Affine.CoordinateRing.mk]⟩
      obtain ⟨y, hy⟩ := h3 h2
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      exact (Algebra.IsIntegral.isIntegral y).map (IsScalarTower.toAlgHom A R L)

lemma dede : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain A F L R

lemma exists_y (x : K) : ∃ y : K, W.Nonsingular x y := by
  have hd : (X ^ 2 + X - C (x ^ 3) : K[X]).degree ≠ 0 := by
    have : (X ^ 2 + X - C (x ^ 3) : K[X]).degree = 2 := by compute_degree!
    rw [this]; decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 + X - C (x ^ 3) : K[X]) hd
  refine ⟨y, ?_⟩
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hy
  refine ⟨?_, Or.inr ?_⟩
  · simp
    linear_combination hy
  · simp [two_K]

lemma point_inf : Infinite W.Point := by
  refine Infinite.of_injective (fun x : K => WeierstrassCurve.Affine.Point.some x _ (Classical.choose_spec (exists_y x))) ?_
  intro a b hab
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hab
  exact hab.1

lemma class_inf : Infinite (ClassGroup R) := by
  classical
  have := point_inf
  exact Infinite.of_injective (fun P : W.Point => Additive.toMul (WeierstrassCurve.Affine.Point.toClass P))
    (Additive.toMul.injective.comp WeierstrassCurve.Affine.Point.toClass_injective)

end OMA.W211

theorem OMA.solution : type_of% @OMA.S_mo_95652.main := ⟨OMA.W211.dede, OMA.W211.class_inf⟩

