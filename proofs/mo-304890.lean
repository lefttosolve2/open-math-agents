import OMAStatements.S_mo_304890
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_304890

open OMA.S_mo_304890
open MvPolynomial

/-! ### General finite-module helper for ring homomorphisms -/

private lemma module_finite_of_alg_basis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (b : Fin n → S)
    (hb : ∀ y : S, ∃ c : Fin n → R, y = ∑ i : Fin n, algebraMap R S (c i) * b i) :
    Module.Finite R S := by
  classical
  refine Module.Finite.of_fg_top ⟨Finset.univ.image b, ?_⟩
  rw [eq_top_iff]
  intro y _
  rcases hb y with ⟨c, rfl⟩
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ (c i)
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ i))))

private lemma module_finite_of_ringHom_basis {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (b : Fin n → S)
    (hb : ∀ y : S, ∃ c : Fin n → R, y = ∑ i : Fin n, φ (c i) * b i) :
    @Module.Finite R S _ _ φ.toAlgebra.toModule :=
  @module_finite_of_alg_basis R S _ _ φ.toAlgebra n b hb

/-! ### Helper lemmas for `pderiv` on `Fin 2` -/

private lemma pderiv_X_zero_fin2 {k : Type*} [CommRing k] :
    pderiv (0 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) k) = 1 := by
  simp

private lemma pderiv_X_one_fin2 {k : Type*} [CommRing k] :
    pderiv (1 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) k) = 1 := by
  simp

private lemma pderiv_X_zero_one_fin2 {k : Type*} [CommRing k] :
    pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) k) = 0 := by
  simp

private lemma pderiv_X_one_zero_fin2 {k : Type*} [CommRing k] :
    pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) k) = 0 := by
  simp

/-! ### Part 1: Global projective squaring cover `ℙ²_k → ℙ²_k` -/

private lemma sqProjMap_eq_zero {k : Type*} [Field k] (x : Fin 3 → k)
    (h : sqProjMap x = 0) : x = 0 := by
  funext i
  have hi : (x i) ^ 2 = 0 := congr_fun h i
  exact sq_eq_zero_iff.mp hi

private lemma sqProjMap_homog {k : Type*} [CommRing k] (c : k) (x : Fin 3 → k) :
    sqProjMap (fun i => c * x i) = fun i => c ^ 2 * sqProjMap x i := by
  funext i
  simp [sqProjMap, mul_pow]

private lemma sqCoverHom_monomial {k : Type*} [CommRing k] (d : Fin 2 →₀ ℕ) (c : k) :
    sqCoverHom (monomial d c) = monomial (2 • d) c := by
  rw [monomial_eq, map_mul, map_finsuppProd]
  have hC : sqCoverHom (C c) = C c := aeval_C sqAffineMap c
  rw [hC]
  have hprod :
      (d.prod fun i e => sqCoverHom (X i ^ e)) =
      ((2 • d).prod fun i e => (X i : MvPolynomial (Fin 2) k) ^ e) := by
    rw [Finsupp.prod, Finsupp.prod]
    have hsupp : (2 • d).support = d.support := by
      ext i
      simp [Finsupp.mem_support_iff]
    rw [hsupp]
    refine Finset.prod_congr rfl fun i _ => ?_
    fin_cases i
    · simp [sqCoverHom, sqAffineMap, ← pow_mul]
    · simp [sqCoverHom, sqAffineMap, ← pow_mul]
  rw [hprod, ← monomial_eq]

private lemma coeff_two_smul_sqCoverHom {k : Type*} [CommRing k]
    (f : MvPolynomial (Fin 2) k) (m : Fin 2 →₀ ℕ) :
    coeff (2 • m) (sqCoverHom f) = coeff m f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [sqCoverHom_monomial, coeff_monomial, coeff_monomial]
    have hiff : (2 • d = 2 • m) ↔ d = m := by
      constructor
      · intro h
        ext i
        have hi := DFunLike.congr_fun h i
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
        omega
      · intro h
        rw [h]
    by_cases hdm : d = m
    · rw [if_pos (hiff.mpr hdm), if_pos hdm]
    · rw [if_neg (mt hiff.mp hdm), if_neg hdm]
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq]

private lemma sqCoverHom_injective {k : Type*} [CommRing k] :
    Function.Injective (sqCoverHom (k := k)) := by
  intro f g hfg
  ext m
  have h1 := coeff_two_smul_sqCoverHom f m
  have h2 := coeff_two_smul_sqCoverHom g m
  rw [← h1, ← h2, hfg]

private lemma sqCoverHom_finite {k : Type*} [CommRing k] :
    @Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) _ _
      (sqCoverHom (k := k)).toRingHom.toAlgebra.toModule := by
  let b : Fin 4 → MvPolynomial (Fin 2) k := ![1, X 0, X 1, X 0 * X 1]
  refine module_finite_of_ringHom_basis (sqCoverHom (k := k)).toRingHom b ?_
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmon : monomial d c =
        sqCoverHom (C c * X 0 ^ (d 0 / 2) * X 1 ^ (d 1 / 2)) *
          (X 0 ^ (d 0 % 2) * X 1 ^ (d 1 % 2)) := by
      rw [monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · rw [Fin.prod_univ_two]
        simp only [map_mul, aeval_C, map_pow, sqCoverHom, aeval_X, sqAffineMap,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ d 0 =
            (X 0 ^ 2) ^ (d 0 / 2) * X 0 ^ (d 0 % 2) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ d 1 =
            (X 1 ^ 2) ^ (d 1 / 2) * X 1 ^ (d 1 % 2) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        rw [h0, h1, MvPolynomial.algebraMap_eq]
        ring
      · intro i _
        simp
    set r : MvPolynomial (Fin 2) k := C c * X 0 ^ (d 0 / 2) * X 1 ^ (d 1 / 2)
    have h0 : d 0 % 2 = 0 ∨ d 0 % 2 = 1 := Nat.mod_two_eq_zero_or_one (d 0)
    have h1 : d 1 % 2 = 0 ∨ d 1 % 2 = 1 := Nat.mod_two_eq_zero_or_one (d 1)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · refine ⟨![r, 0, 0, 0], ?_⟩
      rw [hmon, h0, h1]
      simp [Fin.sum_univ_four, b]
    · refine ⟨![0, 0, r, 0], ?_⟩
      rw [hmon, h0, h1]
      simp [Fin.sum_univ_four, b]
    · refine ⟨![0, r, 0, 0], ?_⟩
      rw [hmon, h0, h1]
      simp [Fin.sum_univ_four, b]
    · refine ⟨![0, 0, 0, r], ?_⟩
      rw [hmon, h0, h1]
      simp [Fin.sum_univ_four, b]
  | add p q hp hq =>
    rcases hp with ⟨cp, rfl⟩
    rcases hq with ⟨cq, rfl⟩
    refine ⟨fun i => cp i + cq i, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]

private lemma sq_jacobian_det {k : Type*} [CommRing k] :
    (jacobianMatrix (sqAffineMap (k := k))).det =
      4 * X 0 * X 1 := by
  rw [Matrix.det_fin_two]
  simp only [jacobianMatrix, sqAffineMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Derivation.leibniz_pow, pderiv_X_zero_fin2, pderiv_X_one_fin2, pderiv_X_zero_one_fin2,
    pderiv_X_one_zero_fin2, smul_eq_mul]
  ring

private lemma sq_branch_locus {k : Type*} [Field k] [CharZero k] (p : Fin 2 → k) :
    eval p (jacobianMatrix (sqAffineMap (k := k))).det = 0 ↔
      eval (fun i => eval p (sqAffineMap i)) (sqBranchPoly (k := k)) = 0 := by
  rw [sq_jacobian_det]
  simp only [sqBranchPoly, sqAffineMap, map_mul, eval_X, map_ofNat, map_pow,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h4 : (4 : k) ≠ 0 := by norm_num
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h40 | h1
    · rcases mul_eq_zero.mp h40 with h4' | h0
      · exact (h4 h4').elim
      · simp [h0]
    · simp [h1]
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · rw [sq_eq_zero_iff.mp h0]; ring
    · rw [sq_eq_zero_iff.mp h1]; ring

private lemma sq_branch_singular {k : Type*} [CommRing k] :
    isSingularCurveAt (sqBranchPoly (k := k)) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sqBranchPoly]
  · simp [sqBranchPoly, Derivation.leibniz]
  · simp [sqBranchPoly, Derivation.leibniz]

private lemma sq_hessian_det {k : Type*} [CommRing k] :
    (hessianMatrix (sqBranchPoly (k := k))).det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [hessianMatrix, sqBranchPoly, Derivation.leibniz,
    pderiv_X_zero_fin2, pderiv_X_one_fin2, pderiv_X_zero_one_fin2, pderiv_X_one_zero_fin2,
    smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
  ring

/-! ### Part 2: Irreducible cuspidal `S₃`-quotient / Vieta morphism `𝔸²_k → 𝔸²_k` -/

private lemma vieta_S3_invariant {k : Type*} [Field k] [CharZero k]
    (x : Fin 3 → k) (hx : x 0 + x 1 + x 2 = 0) (σ : Equiv.Perm (Fin 3)) :
    (fun i => eval ![x (σ 0), x (σ 1)] (vietaAffineMap i)) =
    (fun i => eval ![x 0, x 1] (vietaAffineMap i)) := by
  have hsum : x (σ 0) + x (σ 1) + x (σ 2) = 0 := by
    have h1 : ∑ i : Fin 3, x (σ i) = ∑ i : Fin 3, x i :=
      Equiv.sum_comp σ x
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h1
    rw [h1, hx]
  have hsq : x (σ 0) ^ 2 + x (σ 1) ^ 2 + x (σ 2) ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    have h1 : ∑ i : Fin 3, (x (σ i)) ^ 2 = ∑ i : Fin 3, (x i) ^ 2 :=
      Equiv.sum_comp σ (fun i => (x i) ^ 2)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h1
    exact h1
  have hprod : x (σ 0) * x (σ 1) * x (σ 2) = x 0 * x 1 * x 2 := by
    have h1 : ∏ i : Fin 3, x (σ i) = ∏ i : Fin 3, x i :=
      Equiv.prod_comp σ x
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at h1
    exact h1
  have hx2 : x 2 = -(x 0 + x 1) := eq_neg_of_add_eq_zero_right hx
  have hs2 : x (σ 2) = -(x (σ 0) + x (σ 1)) := eq_neg_of_add_eq_zero_right hsum
  funext i
  fin_cases i
  · change eval ![x (σ 0), x (σ 1)] (-(X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)) =
      eval ![x 0, x 1] (-(X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2))
    simp only [map_neg, map_add, map_pow, map_mul, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h2 : (2 : k) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    calc
      2 * -(x (σ 0) ^ 2 + x (σ 0) * x (σ 1) + x (σ 1) ^ 2)
          = -(x (σ 0) ^ 2 + x (σ 1) ^ 2 + (-(x (σ 0) + x (σ 1))) ^ 2) := by ring
      _ = -(x (σ 0) ^ 2 + x (σ 1) ^ 2 + x (σ 2) ^ 2) := by rw [← hs2]
      _ = -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by rw [hsq]
      _ = -(x 0 ^ 2 + x 1 ^ 2 + (-(x 0 + x 1)) ^ 2) := by rw [hx2]
      _ = 2 * -(x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) := by ring
  · change eval ![x (σ 0), x (σ 1)] (-(X 0 * X 1 * (X 0 + X 1))) =
      eval ![x 0, x 1] (-(X 0 * X 1 * (X 0 + X 1)))
    simp only [map_neg, map_mul, map_add, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc
      -(x (σ 0) * x (σ 1) * (x (σ 0) + x (σ 1)))
          = x (σ 0) * x (σ 1) * (-(x (σ 0) + x (σ 1))) := by ring
      _ = x (σ 0) * x (σ 1) * x (σ 2) := by rw [← hs2]
      _ = x 0 * x 1 * x 2 := hprod
      _ = x 0 * x 1 * (-(x 0 + x 1)) := by rw [hx2]
      _ = -(x 0 * x 1 * (x 0 + x 1)) := by ring

private noncomputable def mvFin2ToPolyPoly (k : Type*) [CommRing k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
  ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv k 1)).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)))

private lemma mvFin2ToPolyPoly_X0 {k : Type*} [CommRing k] :
    mvFin2ToPolyPoly k (X 0) = Polynomial.C Polynomial.X := by
  have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  simp only [mvFin2ToPolyPoly, AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
    Equiv.swap_apply_left, h1, finSuccEquiv_X_succ]
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingHom (Polynomial.C (X 0)) =
    Polynomial.C Polynomial.X
  rw [Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv]

private lemma mvFin2ToPolyPoly_X1 {k : Type*} [CommRing k] :
    mvFin2ToPolyPoly k (X 1) = Polynomial.X := by
  simp only [mvFin2ToPolyPoly, AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
    Equiv.swap_apply_right, finSuccEquiv_X_zero]
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingHom Polynomial.X = Polynomial.X
  exact Polynomial.map_X _

private lemma poly_comp_neg_sq_injective {k : Type*} [Field k] :
    Function.Injective (fun p : Polynomial k => p.comp (-(Polynomial.X ^ 2))) := by
  intro p q hpq
  dsimp only at hpq
  have hsub : (p - q).comp (-(Polynomial.X ^ 2)) = 0 := by
    rw [Polynomial.sub_comp, hpq, sub_self]
  by_contra hne
  have hnz : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (-(Polynomial.X ^ 2 : Polynomial k)).natDegree = 2 := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  have hcomp_ne : (p - q).comp (-(Polynomial.X ^ 2)) ≠ 0 := by
    intro h0
    have hnd : ((p - q).comp (-(Polynomial.X ^ 2))).natDegree =
        (p - q).natDegree * (-(Polynomial.X ^ 2 : Polynomial k)).natDegree :=
      Polynomial.natDegree_comp
    by_cases hdeg0 : (p - q).natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at h0 hnz
      rw [Polynomial.C_comp] at h0
      exact hnz h0
    · have hpos : 0 < ((p - q).comp (-(Polynomial.X ^ 2))).natDegree := by
        rw [hnd, hdeg]
        omega
      rw [h0, Polynomial.natDegree_zero] at hpos
      omega
  exact hcomp_ne hsub

private lemma vietaCoverHom_X1_ne_zero {k : Type*} [Field k] [CharZero k] :
    vietaCoverHom (k := k) (X 1) ≠ 0 := by
  intro h
  have hev := congr_arg (eval ![1, 1]) h
  simp only [vietaCoverHom, aeval_X, vietaAffineMap, Matrix.cons_val_one, map_neg, map_mul,
    map_add, eval_X, Matrix.cons_val_zero, map_zero] at hev
  norm_num at hev

private lemma poly_shift_decomp {R : Type*} [CommRing R] (P : Polynomial R) :
    ∃ Q : Polynomial R,
      P = Polynomial.C (P.coeff 0) + Polynomial.X * Q ∧
      Q.natDegree ≤ P.natDegree - 1 := by
  let Q : Polynomial R :=
    ∑ i ∈ Finset.range P.natDegree, Polynomial.C (P.coeff (i + 1)) * Polynomial.X ^ i
  refine ⟨Q, ?_, ?_⟩
  · ext m
    cases m with
    | zero =>
      simp [Q]
    | succ m =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < P.natDegree
      · rw [Finset.sum_eq_single m]
        · simp
        · intro i _ him
          rw [if_neg (Ne.symm him)]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hm)).elim
      · have hzero : P.coeff (m + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        have him : i ≠ m := by
          have := Finset.mem_range.mp hi
          omega
        rw [if_neg (Ne.symm him)]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    apply Finset.sum_eq_zero
    intro i hi
    have hi_lt : i < P.natDegree := Finset.mem_range.mp hi
    have hne : m ≠ i := by omega
    rw [if_neg hne]

private lemma eval_v0_vietaCoverHom_C {k : Type*} [CommRing k] (q : Polynomial k) :
    MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)]
        (vietaCoverHom ((mvFin2ToPolyPoly k).symm (Polynomial.C q))) =
      q.comp (-(Polynomial.X ^ 2)) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, map_add, map_add, Polynomial.add_comp, hp₁, hp₂]
  | monomial m a =>
    have hC : (mvFin2ToPolyPoly k).symm (Polynomial.C (Polynomial.monomial m a)) =
        C a * X 0 ^ m := by
      apply (mvFin2ToPolyPoly k).injective
      rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, mvFin2ToPolyPoly_X0]
      have ha : mvFin2ToPolyPoly k (C a) = Polynomial.C (Polynomial.C a) :=
        (mvFin2ToPolyPoly k).commutes a
      rw [ha, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rw [hC, map_mul, map_pow, vietaCoverHom, aeval_C, map_mul, map_pow, AlgHom.commutes]
    simp only [aeval_X, vietaAffineMap, Matrix.cons_val_zero, map_neg, map_add, map_pow, map_mul,
      Matrix.cons_val_one, mul_zero, zero_pow two_ne_zero, add_zero, Polynomial.algebraMap_eq,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]

private lemma vietaCoverHom_injective_aux {k : Type*} [Field k] [CharZero k] :
    ∀ (n : ℕ) (P : Polynomial (Polynomial k)), P.natDegree ≤ n →
      vietaCoverHom ((mvFin2ToPolyPoly k).symm P) = 0 → P = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hdeg h0
    have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
    rw [hP] at h0 ⊢
    have hcomp := eval_v0_vietaCoverHom_C (k := k) (P.coeff 0)
    rw [h0, map_zero] at hcomp
    have hcoeff0 : P.coeff 0 = 0 := by
      apply poly_comp_neg_sq_injective
      dsimp only
      rw [← hcomp, Polynomial.zero_comp]
    rw [hcoeff0, map_zero]
  | succ n ih =>
    intro P hdeg h0
    let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
      MvPolynomial.aeval ![Polynomial.X, 0]
    have hX1 : (mvFin2ToPolyPoly k).symm Polynomial.X = X 1 := by
      apply (mvFin2ToPolyPoly k).injective
      rw [AlgEquiv.apply_symm_apply, mvFin2ToPolyPoly_X1]
    have hφX1 : φ (vietaCoverHom ((mvFin2ToPolyPoly k).symm Polynomial.X)) = 0 := by
      rw [hX1]
      simp [φ, vietaCoverHom, vietaAffineMap]
    rcases poly_shift_decomp P with ⟨Q, hdecomp, hQdeg⟩
    have hφP : φ (vietaCoverHom ((mvFin2ToPolyPoly k).symm P)) =
        (P.coeff 0).comp (-(Polynomial.X ^ 2)) := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, hφX1, zero_mul, add_zero]
      exact eval_v0_vietaCoverHom_C (k := k) (P.coeff 0)
    rw [h0, map_zero] at hφP
    have hcoeff0 : P.coeff 0 = 0 := by
      apply poly_comp_neg_sq_injective
      dsimp only
      rw [← hφP, Polynomial.zero_comp]
    rw [hcoeff0, map_zero, zero_add] at hdecomp
    have hmul0 : vietaCoverHom (k := k) (X 1) *
        vietaCoverHom ((mvFin2ToPolyPoly k).symm Q) = 0 := by
      rw [← hX1, ← map_mul, ← map_mul, ← hdecomp, h0]
    have hQ0 : vietaCoverHom ((mvFin2ToPolyPoly k).symm Q) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left vietaCoverHom_X1_ne_zero
    have hQ_eq : Q = 0 := ih Q (by omega) hQ0
    rw [hdecomp, hQ_eq, mul_zero]

private lemma vietaCoverHom_injective {k : Type*} [Field k] [CharZero k] :
    Function.Injective (vietaCoverHom (k := k)) := by
  intro f g hfg
  have hsub : vietaCoverHom (f - g) = 0 := by
    rw [map_sub, hfg, sub_self]
  let P := mvFin2ToPolyPoly k (f - g)
  have hP0 : P = 0 := by
    refine vietaCoverHom_injective_aux P.natDegree P le_rfl ?_
    simpa [P] using hsub
  have hfg0 : f - g = 0 := by
    apply (mvFin2ToPolyPoly k).injective
    simpa [P] using hP0
  exact sub_eq_zero.mp hfg0

private lemma vietaCoverHom_finite {k : Type*} [CommRing k] :
    @Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) _ _
      (vietaCoverHom (k := k)).toRingHom.toAlgebra.toModule := by
  let b : Fin 6 → MvPolynomial (Fin 2) k :=
    ![1, X 0, X 0 ^ 2, X 1, X 0 * X 1, X 0 ^ 2 * X 1]
  refine module_finite_of_ringHom_basis (vietaCoverHom (k := k)).toRingHom b ?_
  let InSpan : MvPolynomial (Fin 2) k → Prop :=
    fun y => ∃ c : Fin 6 → MvPolynomial (Fin 2) k, y = ∑ i : Fin 6, vietaCoverHom (c i) * b i
  have hIn_basis : ∀ j : Fin 6, InSpan (b j) := by
    intro j
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hIn_add : ∀ {x y}, InSpan x → InSpan y → InSpan (x + y) := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨fun i => cx i + cy i, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  have hIn_neg : ∀ {x}, InSpan x → InSpan (-x) := by
    rintro x ⟨cx, rfl⟩
    refine ⟨fun i => -cx i, ?_⟩
    simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
  have hIn_sub : ∀ {x y}, InSpan x → InSpan y → InSpan (x - y) := by
    intro x y hx hy
    rw [sub_eq_add_neg]
    exact hIn_add hx (hIn_neg hy)
  have hIn_mul : ∀ (r : MvPolynomial (Fin 2) k) {x}, InSpan x → InSpan (vietaCoverHom r * x) := by
    rintro r x ⟨cx, rfl⟩
    refine ⟨fun i => r * cx i, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc]
  have hu3_eq : (X 0 : MvPolynomial (Fin 2) k) ^ 3 =
      vietaCoverHom (-X 0) * X 0 + vietaCoverHom (X 1) * 1 := by
    simp only [vietaCoverHom, map_neg, aeval_X, vietaAffineMap, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    ring
  have hv2_eq : (X 1 : MvPolynomial (Fin 2) k) ^ 2 =
      -(X 0 * X 1) - X 0 ^ 2 - vietaCoverHom (X 0) * 1 := by
    simp only [vietaCoverHom, aeval_X, vietaAffineMap, Matrix.cons_val_zero, mul_one]
    ring
  have hpow_u : ∀ a : ℕ, InSpan ((X 0 : MvPolynomial (Fin 2) k) ^ a) := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      match a with
      | 0 => simpa [b] using hIn_basis 0
      | 1 => simpa [b] using hIn_basis 1
      | 2 => simpa [b] using hIn_basis 2
      | a + 3 =>
        have hstep : (X 0 : MvPolynomial (Fin 2) k) ^ (a + 3) =
            vietaCoverHom (-X 0) * (X 0 ^ (a + 1)) + vietaCoverHom (X 1) * (X 0 ^ a) := by
          calc
            (X 0 : MvPolynomial (Fin 2) k) ^ (a + 3) = X 0 ^ a * X 0 ^ 3 := by ring
            _ = X 0 ^ a * (vietaCoverHom (-X 0) * X 0 + vietaCoverHom (X 1) * 1) := by
              rw [hu3_eq]
            _ = vietaCoverHom (-X 0) * X 0 ^ (a + 1) + vietaCoverHom (X 1) * X 0 ^ a := by ring
        rw [hstep]
        exact hIn_add (hIn_mul (-X 0) (ih (a + 1) (by omega)))
          (hIn_mul (X 1) (ih a (by omega)))
  have hpow_uv : ∀ a : ℕ, InSpan ((X 0 : MvPolynomial (Fin 2) k) ^ a * X 1) := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      match a with
      | 0 => simpa [b] using hIn_basis 3
      | 1 => simpa [b] using hIn_basis 4
      | 2 => simpa [b] using hIn_basis 5
      | a + 3 =>
        have hstep : (X 0 : MvPolynomial (Fin 2) k) ^ (a + 3) * X 1 =
            vietaCoverHom (-X 0) * (X 0 ^ (a + 1) * X 1) +
              vietaCoverHom (X 1) * (X 0 ^ a * X 1) := by
          calc
            (X 0 : MvPolynomial (Fin 2) k) ^ (a + 3) * X 1 = X 0 ^ a * X 0 ^ 3 * X 1 := by ring
            _ = X 0 ^ a * (vietaCoverHom (-X 0) * X 0 + vietaCoverHom (X 1) * 1) * X 1 := by
              rw [hu3_eq]
            _ = vietaCoverHom (-X 0) * (X 0 ^ (a + 1) * X 1) +
                vietaCoverHom (X 1) * (X 0 ^ a * X 1) := by ring
        rw [hstep]
        exact hIn_add (hIn_mul (-X 0) (ih (a + 1) (by omega)))
          (hIn_mul (X 1) (ih a (by omega)))
  have hpow_both : ∀ b_exp a : ℕ, InSpan ((X 0 : MvPolynomial (Fin 2) k) ^ a * X 1 ^ b_exp) := by
    intro b_exp
    induction b_exp using Nat.strong_induction_on with
    | h b_exp ih =>
      intro a
      match b_exp with
      | 0 => simpa using hpow_u a
      | 1 => simpa using hpow_uv a
      | b_exp + 2 =>
        have hstep : (X 0 : MvPolynomial (Fin 2) k) ^ a * X 1 ^ (b_exp + 2) =
            -(X 0 ^ (a + 1) * X 1 ^ (b_exp + 1)) - (X 0 ^ (a + 2) * X 1 ^ b_exp) -
              vietaCoverHom (X 0) * (X 0 ^ a * X 1 ^ b_exp) := by
          calc
            (X 0 : MvPolynomial (Fin 2) k) ^ a * X 1 ^ (b_exp + 2)
                = X 0 ^ a * X 1 ^ b_exp * X 1 ^ 2 := by ring
            _ = X 0 ^ a * X 1 ^ b_exp * (-(X 0 * X 1) - X 0 ^ 2 - vietaCoverHom (X 0) * 1) := by
              rw [hv2_eq]
            _ = -(X 0 ^ (a + 1) * X 1 ^ (b_exp + 1)) - (X 0 ^ (a + 2) * X 1 ^ b_exp) -
                vietaCoverHom (X 0) * (X 0 ^ a * X 1 ^ b_exp) := by ring
        rw [hstep]
        exact hIn_sub
          (hIn_sub (hIn_neg (ih (b_exp + 1) (by omega) (a + 1))) (ih b_exp (by omega) (a + 2)))
          (hIn_mul (X 0) (ih b_exp (by omega) a))
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmon : monomial d c =
        vietaCoverHom (C c) * ((X 0 : MvPolynomial (Fin 2) k) ^ d 0 * X 1 ^ d 1) := by
      rw [vietaCoverHom, aeval_C, monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · rw [Fin.prod_univ_two]; rfl
      · intro i _; simp
    rw [hmon]
    exact hIn_mul (C c) (hpow_both (d 1) (d 0))
  | add p q hp hq =>
    exact hIn_add hp hq

private lemma vieta_jacobian_det {k : Type*} [CommRing k] :
    (jacobianMatrix (vietaAffineMap (k := k))).det =
      (2 * X 0 + X 1) * (X 0 + 2 * X 1) * (X 0 - X 1) := by
  rw [Matrix.det_fin_two]
  simp only [jacobianMatrix, vietaAffineMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X_zero_fin2, pderiv_X_one_fin2, pderiv_X_zero_one_fin2, pderiv_X_one_zero_fin2,
    smul_eq_mul]
  ring

private lemma vieta_jacobian_sq_eq_disc {k : Type*} [CommRing k] :
    ((jacobianMatrix (vietaAffineMap (k := k))).det) ^ 2 =
      -(vietaCoverHom (cuspBranchPoly (k := k))) := by
  rw [vieta_jacobian_det]
  simp only [vietaCoverHom, cuspBranchPoly, vietaAffineMap, map_add, map_mul, map_pow,
    map_ofNat, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma cuspBranchPoly_irreducible {k : Type*} [Field k] [CharZero k] :
    Irreducible (cuspBranchPoly (k := k)) := by
  let e := (mvFin2ToPolyPoly k).toRingEquiv
  have he : e (cuspBranchPoly (k := k)) =
      Polynomial.C (4 * Polynomial.X ^ 3) + Polynomial.C (27 : Polynomial k) * Polynomial.X ^ 2 := by
    simp only [e, AlgEquiv.coe_ringEquiv, cuspBranchPoly,
      map_add, map_mul, map_pow, map_ofNat, mvFin2ToPolyPoly_X0, mvFin2ToPolyPoly_X1]
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  change Irreducible (e (cuspBranchPoly (k := k)))
  rw [he]
  set P : Polynomial (Polynomial k) :=
    Polynomial.C (4 * Polynomial.X ^ 3) + Polynomial.C (27 : Polynomial k) * Polynomial.X ^ 2
  have h27 : (27 : Polynomial k) ≠ 0 := by
    intro h
    have h0 := congr_arg (fun q : Polynomial k => q.eval 0) h
    simp at h0
  have h4 : (4 : k) ≠ 0 := by norm_num
  have hdegP : P.natDegree = 2 := by
    have hlt : (Polynomial.C (4 * Polynomial.X ^ 3 : Polynomial k)).natDegree <
        (Polynomial.C (27 : Polynomial k) * Polynomial.X ^ 2).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow 2 27 h27]
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X_pow 2 27 h27]
  have hP_coeff0 : P.coeff 0 = 4 * Polynomial.X ^ 3 := by
    rw [show P = Polynomial.C (4 * Polynomial.X ^ 3) + Polynomial.C (27 : Polynomial k) * Polynomial.X ^ 2 from rfl,
      Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
    simp
  have hP_coeff1 : P.coeff 1 = 0 := by
    rw [show P = Polynomial.C (4 * Polynomial.X ^ 3) + Polynomial.C (27 : Polynomial k) * Polynomial.X ^ 2 from rfl,
      Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
    simp
  have hP_coeff2 : P.coeff 2 = 27 := by
    rw [show P = Polynomial.C (4 * Polynomial.X ^ 3) + Polynomial.C (27 : Polynomial k) * Polynomial.X ^ 2 from rfl,
      Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
    simp
  have hP_ne : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdegP
    omega
  refine ⟨?_, ?_⟩
  · intro hunit
    have h0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := by
      intro h; rw [h, zero_mul] at hfg; exact hP_ne hfg
    have hg0 : g ≠ 0 := by
      intro h; rw [h, mul_zero] at hfg; exact hP_ne hfg
    have hsum : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdegP]
    have hunit_of_deg0 : ∀ (u v : Polynomial (Polynomial k)),
        P = u * v → u.natDegree = 0 → IsUnit u := by
      intro u v huv hu0
      have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu0
      have hc2 : u.coeff 0 * v.coeff 2 = 27 := by
        have := congr_arg (fun q : Polynomial (Polynomial k) => q.coeff 2) huv
        rw [hP_coeff2, huC, Polynomial.coeff_C_mul] at this
        exact this.symm
      have hu_ne : u.coeff 0 ≠ 0 := by
        intro h; rw [h, zero_mul] at hc2; exact h27 hc2.symm
      have hv_ne : v.coeff 2 ≠ 0 := by
        intro h; rw [h, mul_zero] at hc2; exact h27 hc2.symm
      have hdeg27 : (27 : Polynomial k).natDegree = 0 := by
        change (Polynomial.C (27 : k)).natDegree = 0
        exact Polynomial.natDegree_C 27
      have hu_deg0 : (u.coeff 0).natDegree = 0 := by
        have h := Polynomial.natDegree_mul hu_ne hv_ne
        rw [hc2, hdeg27] at h
        omega
      have hu_eqC : u.coeff 0 = Polynomial.C ((u.coeff 0).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
      have hc0_ne : (u.coeff 0).coeff 0 ≠ 0 := by
        intro h; rw [h, map_zero] at hu_eqC; exact hu_ne hu_eqC
      rw [huC, hu_eqC]
      exact (isUnit_iff_ne_zero.mpr hc0_ne).map Polynomial.C |>.map Polynomial.C
    by_cases hfdeg : f.natDegree = 0
    · exact Or.inl (hunit_of_deg0 f g hfg hfdeg)
    · by_cases hgdeg : g.natDegree = 0
      · exact Or.inr (hunit_of_deg0 g f (by rw [mul_comm]; exact hfg) hgdeg)
      · exfalso
        have hf1 : f.natDegree = 1 := by omega
        have hg1 : g.natDegree = 1 := by omega
        set a0 : Polynomial k := f.coeff 0
        set a1 : Polynomial k := f.coeff 1
        set b0 : Polynomial k := g.coeff 0
        set b1 : Polynomial k := g.coeff 1
        have hf_eq : f = Polynomial.C a0 + Polynomial.C a1 * Polynomial.X := by
          apply Polynomial.ext
          intro n
          match n with
          | 0 => simp [a0]
          | 1 => simp [a1]
          | n + 2 =>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp
        have hg_eq : g = Polynomial.C b0 + Polynomial.C b1 * Polynomial.X := by
          apply Polynomial.ext
          intro n
          match n with
          | 0 => simp [b0]
          | 1 => simp [b1]
          | n + 2 =>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp
        have hmul_eq : f * g = Polynomial.C (a0 * b0) +
            Polynomial.C (a0 * b1 + a1 * b0) * Polynomial.X +
            Polynomial.C (a1 * b1) * Polynomial.X ^ 2 := by
          rw [hf_eq, hg_eq]
          simp only [map_mul, map_add]
          ring
        have hc0 : a0 * b0 = 4 * Polynomial.X ^ 3 := by
          have h := congr_arg (fun q : Polynomial (Polynomial k) => q.coeff 0) (hfg.trans hmul_eq)
          rw [hP_coeff0, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow] at h
          simpa using h.symm
        have hc1 : a0 * b1 + a1 * b0 = 0 := by
          have h := congr_arg (fun q : Polynomial (Polynomial k) => q.coeff 1) (hfg.trans hmul_eq)
          rw [hP_coeff1, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow] at h
          simpa using h.symm
        have hc2 : a1 * b1 = 27 := by
          have h := congr_arg (fun q : Polynomial (Polynomial k) => q.coeff 2) (hfg.trans hmul_eq)
          rw [hP_coeff2, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow] at h
          simpa using h.symm
        have ha1_ne : a1 ≠ 0 := by
          intro h; rw [h, zero_mul] at hc2; exact h27 hc2.symm
        have hb1_ne : b1 ≠ 0 := by
          intro h; rw [h, mul_zero] at hc2; exact h27 hc2.symm
        have hdeg27 : (27 : Polynomial k).natDegree = 0 := by
          change (Polynomial.C (27 : k)).natDegree = 0
          exact Polynomial.natDegree_C 27
        have ha1_deg : a1.natDegree = 0 := by
          have h := Polynomial.natDegree_mul ha1_ne hb1_ne
          rw [hc2, hdeg27] at h
          omega
        have hb1_deg : b1.natDegree = 0 := by
          have h := Polynomial.natDegree_mul ha1_ne hb1_ne
          rw [hc2, hdeg27] at h
          omega
        have hrel : -(b1 * a0 ^ 2) = a1 * (4 * Polynomial.X ^ 3) := by
          have h1 : a1 * b0 = -(a0 * b1) := eq_neg_of_add_eq_zero_right hc1
          calc
            -(b1 * a0 ^ 2) = a0 * (-(a0 * b1)) := by ring
            _ = a0 * (a1 * b0) := by rw [← h1]
            _ = a1 * (a0 * b0) := by ring
            _ = a1 * (4 * Polynomial.X ^ 3) := by rw [hc0]
        have h4X_ne : (4 * Polynomial.X ^ 3 : Polynomial k) ≠ 0 := by
          intro hz
          have hdeg3 : (4 * Polynomial.X ^ 3 : Polynomial k).natDegree = 3 := by
            change (Polynomial.C (4 : k) * Polynomial.X ^ 3).natDegree = 3
            exact Polynomial.natDegree_C_mul_X_pow 3 4 h4
          rw [hz, Polynomial.natDegree_zero] at hdeg3
          omega
        have ha0_ne : a0 ≠ 0 := by
          intro h
          rw [h, zero_mul] at hc0
          exact h4X_ne hc0.symm
        have hdeg_lhs : (-(b1 * a0 ^ 2)).natDegree = 2 * a0.natDegree := by
          rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hb1_ne (pow_ne_zero 2 ha0_ne),
            hb1_deg, zero_add, Polynomial.natDegree_pow]
        have hdeg_rhs : (a1 * (4 * Polynomial.X ^ 3)).natDegree = 3 := by
          rw [Polynomial.natDegree_mul ha1_ne h4X_ne, ha1_deg, zero_add]
          change (Polynomial.C (4 : k) * Polynomial.X ^ 3).natDegree = 3
          exact Polynomial.natDegree_C_mul_X_pow 3 4 h4
        rw [hrel] at hdeg_lhs
        omega

private lemma cusp_singular {k : Type*} [CommRing k] :
    isSingularCurveAt (cuspBranchPoly (k := k)) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cuspBranchPoly]
  · simp [cuspBranchPoly, map_add, map_mul, map_pow]
  · simp [cuspBranchPoly, map_add, map_mul, map_pow]

private lemma cusp_hessian_det_zero {k : Type*} [CommRing k] :
    eval (fun _ => 0) (hessianMatrix (cuspBranchPoly (k := k))).det = 0 := by
  rw [Matrix.det_fin_two]
  simp [hessianMatrix, cuspBranchPoly, map_add, map_mul, map_pow]

/-! ### Part 3: Characteristic-0 double cover criterion vs. characteristic-2 del Pezzo -/

private lemma pderiv_rename_castSucc {k : Type*} [CommRing k]
    (g : MvPolynomial (Fin 2) k) (j : Fin 2) :
    pderiv j.castSucc (rename Fin.castSucc g) = rename Fin.castSucc (pderiv j g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective 2 h)
      simp [pderiv_X, hij, hne]

private lemma pderiv_two_rename_castSucc {k : Type*} [CommRing k]
    (g : MvPolynomial (Fin 2) k) :
    pderiv (2 : Fin 3) (rename Fin.castSucc g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hne : i.castSucc ≠ (2 : Fin 3) := Fin.castSucc_lt_last i |>.ne
    simp [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X, hne]

private lemma doubleCover_smooth_iff {k : Type*} [Field k]
    (g : MvPolynomial (Fin 2) k) (a b : k) :
    isSmoothSurfaceAt (doubleCoverPoly g) ![a, b, 0] ↔ isSmoothCurveAt g ![a, b] := by
  have hev_rename : ∀ h : MvPolynomial (Fin 2) k,
      eval ![a, b, 0] (rename Fin.castSucc h) = eval ![a, b] h := by
    intro h
    rw [eval_rename]
    have hcomp : ![a, b, 0] ∘ Fin.castSucc = ![a, b] := by
      funext i
      fin_cases i <;> rfl
    rw [hcomp]
  have hF0 : eval ![a, b, 0] (doubleCoverPoly g) = -eval ![a, b] g := by
    simp [doubleCoverPoly, hev_rename]
  have hp0 : eval ![a, b, 0] (pderiv (0 : Fin 3) (doubleCoverPoly g)) =
      -eval ![a, b] (pderiv (0 : Fin 2) g) := by
    have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
    rw [h0, doubleCoverPoly, map_sub, pderiv_rename_castSucc]
    simp [pderiv_X, hev_rename]
  have hp1 : eval ![a, b, 0] (pderiv (1 : Fin 3) (doubleCoverPoly g)) =
      -eval ![a, b] (pderiv (1 : Fin 2) g) := by
    have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
    rw [h1, doubleCoverPoly, map_sub, pderiv_rename_castSucc]
    simp [pderiv_X, hev_rename]
  have hp2 : eval ![a, b, 0] (pderiv (2 : Fin 3) (doubleCoverPoly g)) = 0 := by
    rw [doubleCoverPoly, map_sub, pderiv_two_rename_castSucc, sub_zero]
    simp [pderiv_X]
  simp only [isSmoothSurfaceAt, isSmoothCurveAt, hF0, hp0, hp1, hp2, neg_eq_zero,
    ne_eq, not_true_eq_false, or_false]

private lemma delPezzoChar2_smooth :
    isSmoothSurfaceAt delPezzoChar2Poly ![0, 0, 1] := by
  refine ⟨?_, Or.inl ?_⟩
  · simp [delPezzoChar2Poly]
  · simp [delPezzoChar2Poly, map_sub, map_add, Derivation.leibniz, pderiv_X]

end OMA.P_mo_304890

open OMA.S_mo_304890
open OMA.P_mo_304890

theorem OMA.solution : type_of% @OMA.S_mo_304890.main := by
  refine ⟨fun k _ _ => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨sqProjMap_eq_zero, sqProjMap_homog, sqCoverHom_injective, sqCoverHom_finite,
      sq_jacobian_det, sq_branch_locus, sq_branch_singular, sq_hessian_det⟩
  · exact ⟨vieta_S3_invariant, vietaCoverHom_injective, vietaCoverHom_finite,
      vieta_jacobian_det, vieta_jacobian_sq_eq_disc, cuspBranchPoly_irreducible,
      cusp_singular, cusp_hessian_det_zero⟩
  · intro g a b
    exact doubleCover_smooth_iff g a b
  · exact ⟨delPezzoChar2_smooth, sq_branch_singular⟩
