import OMAStatements.S_mo_304890
import Mathlib

-- Problem: mo-304890
-- Upstream: https://mathoverflow.net/questions/304890
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_304890
open OMA.S_mo_304890 MvPolynomial

variable {k : Type*} [Field k]

private theorem sqJac :
    (jacobianMatrix (sqAffineMap (k := k))).det = 4 * X 0 * X 1 := by
  simp [jacobianMatrix, sqAffineMap, Matrix.det_fin_two, Fin.isValue]
  ring

private theorem vietaJac :
    (jacobianMatrix (vietaAffineMap (k := k))).det =
      (2 * X 0 + X 1) * (X 0 + 2 * X 1) * (X 0 - X 1) := by
  simp [jacobianMatrix, vietaAffineMap, Matrix.det_fin_two, Fin.isValue]
  ring

private theorem chain (f : Fin 2 → MvPolynomial (Fin 2) k)
    (g : MvPolynomial (Fin 2) k) (i : Fin 2) :
    pderiv i (aeval f g) =
      aeval f (pderiv 0 g) * pderiv i (f 0) +
      aeval f (pderiv 1 g) * pderiv i (f 1) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    fin_cases j <;>
      simp only [map_mul, pderiv_mul, aeval_X, hp, pderiv_X, Pi.single_apply, map_add] <;>
      simp <;> ring

private theorem kernel_deriv (f : Fin 2 → MvPolynomial (Fin 2) k)
    (hf : (jacobianMatrix f).det ≠ 0)
    (g : MvPolynomial (Fin 2) k) (hg : aeval f g = 0) (i : Fin 2) :
    aeval f (pderiv i g) = 0 := by
  have h0 := chain f g 0
  have h1 := chain f g 1
  rw [hg, map_zero] at h0 h1
  have hd : pderiv 0 (f 0) * pderiv 1 (f 1) -
      pderiv 1 (f 0) * pderiv 0 (f 1) ≠ 0 := by
    simpa [jacobianMatrix, Matrix.det_fin_two] using hf
  fin_cases i
  · apply (mul_eq_zero.mp (_ : aeval f (pderiv 0 g) *
        (pderiv 0 (f 0) * pderiv 1 (f 1) -
          pderiv 1 (f 0) * pderiv 0 (f 1)) = 0)).resolve_right hd
    linear_combination -pderiv 1 (f 1) * h0 + pderiv 0 (f 1) * h1
  · apply (mul_eq_zero.mp (_ : aeval f (pderiv 1 g) *
        (pderiv 0 (f 0) * pderiv 1 (f 1) -
          pderiv 1 (f 0) * pderiv 0 (f 1)) = 0)).resolve_right hd
    linear_combination pderiv 1 (f 0) * h0 - pderiv 0 (f 0) * h1

private theorem deg_deriv (g : MvPolynomial (Fin 2) k) (i : Fin 2)
    (h : pderiv i g ≠ 0) : (pderiv i g).totalDegree < g.totalDegree := by
  classical
  rw [totalDegree]
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup (s := (pderiv i g).support)
    (f := fun m => m.sum fun _ e => e) (by simpa using h)
  rw [he]
  have hm' : coeff (m + Finsupp.single i 1) g ≠ 0 := by
    have := mem_support_iff.mp hm
    rw [coeff_pderiv] at this
    exact left_ne_zero_of_mul this
  have hh := le_totalDegree (mem_support_iff.mpr hm')
  rw [Finsupp.sum_add_index] at hh
  · simp at hh; omega
  · simp
  · simp

variable [CharZero k]

private theorem inj_of_jac (f : Fin 2 → MvPolynomial (Fin 2) k)
    (hf : (jacobianMatrix f).det ≠ 0) : Function.Injective (aeval (R := k) f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro g hg
  induction hd : g.totalDegree using Nat.strong_induction_on generalizing g with
  | h n ih =>
    have hz : ∀ i : Fin 2, pderiv i g = 0 := by
      intro i
      by_contra hn
      exact hn (ih _ (hd ▸ deg_deriv g i hn) _ (kernel_deriv f hf g hg i) rfl)
    have hc : g = C (coeff 0 g) := by
      ext m
      by_cases hm : m = 0
      · simp [hm]
      · have hi : ∃ i : Fin 2, m i ≠ 0 := by
          by_contra hh
          push Not at hh
          exact hm (Finsupp.ext hh)
        obtain ⟨i, hi⟩ := hi
        have he : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
          apply tsub_add_cancel_of_le
          intro j
          by_cases h : j = i
          · subst j; simp; omega
          · simp [h]
        have hh := congrArg (coeff (m - Finsupp.single i 1)) (hz i)
        rw [coeff_pderiv, he, coeff_zero] at hh
        let m' : Fin 2 →₀ ℕ := m - Finsupp.single i 1
        have hnon : (↑(m' i) + 1 : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' i)
        rw [coeff_C, if_neg (Ne.symm hm)]
        exact (mul_eq_zero.mp hh).resolve_right hnon
    rw [hc] at hg ⊢
    simpa using hg

omit [CharZero k] in
private theorem cover_finite (f : Fin 2 → MvPolynomial (Fin 2) k)
    (h : letI := (aeval (R := k) f).toRingHom.toAlgebra
         ∀ i : Fin 2, IsIntegral (MvPolynomial (Fin 2) k) (X i : MvPolynomial (Fin 2) k)) :
    @Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) _ _
       (aeval (R := k) f).toRingHom.toAlgebra.toModule := by
  classical
  let R := MvPolynomial (Fin 2) k
  let : Algebra R R := (aeval f).toRingHom.toAlgebra
  have ht : Algebra.adjoin R (Set.range (X : Fin 2 → R)) = ⊤ := by
    apply top_unique
    intro g _
    clear ‹g ∈ (⊤ : Subalgebra R R)›
    induction g using MvPolynomial.induction_on with
    | C a =>
      have hh := (Algebra.adjoin R (Set.range (X : Fin 2 → R))).algebraMap_mem (C a)
      change (aeval f) (C a) ∈ _ at hh
      rw [aeval_C, algebraMap_eq] at hh
      exact hh
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hi := fg_adjoin_of_finite (R := R)
    (Set.finite_range (X : Fin 2 → R)) (by rintro x ⟨i, rfl⟩; exact h i)
  rw [ht] at hi
  exact @Module.Finite.of_fg_top R R _ _ (aeval (R := k) f).toRingHom.toAlgebra.toModule hi

omit [CharZero k] in
private theorem sqFinite :
    @Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) _ _
         (sqCoverHom (k := k)).toRingHom.toAlgebra.toModule := by
  apply cover_finite
  intro i
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (X i), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ (by decide)
  · fin_cases i <;> simp [RingHom.algebraMap_toAlgebra, sqAffineMap]

omit [CharZero k] in
private theorem vietaFinite :
    @Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) _ _
         (vietaCoverHom (k := k)).toRingHom.toAlgebra.toModule := by
  apply cover_finite
  intro i
  refine ⟨Polynomial.X ^ 3 + Polynomial.C (X 0) * Polynomial.X - Polynomial.C (X 1), ?_, ?_⟩
  · apply Polynomial.Monic.sub_of_left
    · apply Polynomial.Monic.add_of_left
      · exact Polynomial.monic_X_pow 3
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by
        rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · simp
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by simp))
  · fin_cases i <;> simp [RingHom.algebraMap_toAlgebra, vietaAffineMap] <;> ring

omit [CharZero k] in
private theorem cusp_quad (a : k) (ha : a ≠ 0) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C (C a * (X (0 : Fin 1)) ^ 3)) := by
  let p : Polynomial (MvPolynomial (Fin 1) k) := Polynomial.X ^ 2 + Polynomial.C (C a * X 0 ^ 3)
  have hm : p.Monic := Polynomial.monic_X_pow_add_C _ (by decide)
  have hd : p.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  by_contra hh
  obtain ⟨c, d, hcd, hs⟩ := (hm.not_irreducible_iff_exists_add_mul_eq_coeff hd).mp hh
  have hs' : c + d = 0 := by simpa only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      (show (1 : ℕ) ≠ 2 by decide), (show (1 : ℕ) ≠ 0 by decide), if_false, zero_add] using hs.symm
  have hd' : d = -c := eq_neg_of_add_eq_zero_right hs'
  have hh' : C a * X 0 ^ 3 = c * (-c) := by
    simpa only [p, hd', Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      (show (0 : ℕ) ≠ 2 by decide), if_false, if_true, zero_add] using hcd
  have hc : c ≠ 0 := by
    intro h; rw [h, neg_zero, zero_mul] at hh'
    exact (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ (X_ne_zero _))) hh'
  have hdeg := congrArg (degreeOf (0 : Fin 1)) hh'
  rw [degreeOf_mul_eq (C_ne_zero.mpr ha) (pow_ne_zero _ (X_ne_zero _)), degreeOf_mul_eq hc (neg_ne_zero.mpr hc)] at hdeg
  simp [degreeOf_C, degreeOf_pow_eq, X_ne_zero] at hdeg
  omega

private theorem cusp_irred : Irreducible (cuspBranchPoly (k := k)) := by
  let e := (renameEquiv k (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv k 1)
  let R := MvPolynomial (Fin 1) k
  let a : R := C (4 / 27 : k)
  have ha : a ≠ 0 := by simp [a]
  have h27 : IsUnit (27 : R) := by
    have h : IsUnit (27 : k) := isUnit_iff_ne_zero.mpr (by norm_num)
    rw [← map_ofNat (C : k →+* R) 27]
    exact h.map C
  have he : e (cuspBranchPoly (k := k)) =
      Polynomial.C (27 : R) * (Polynomial.X ^ 2 + Polynomial.C (a * X 0 ^ 3)) := by
    have h0 : e (X 0) = Polynomial.C (X (0 : Fin 1)) := by
      dsimp only [e]; rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_left]
      exact finSuccEquiv_X_succ (j := (0 : Fin 1))
    have h1 : e (X 1) = Polynomial.X := by
      dsimp only [e]; rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero]
    simp only [cuspBranchPoly, map_add, map_mul, map_ofNat, map_pow, h0, h1]
    have ha' : (27 : R) * a = 4 := by
      dsimp [a]
      rw [← map_ofNat (C : k →+* R) 27, ← map_mul]
      norm_num
      exact map_ofNat C 4
    have hC : (27 : Polynomial R) * Polynomial.C a = 4 := by
      rw [← map_ofNat (Polynomial.C : R →+* Polynomial R) 27, ← map_mul, ha', map_ofNat]
    rw [mul_add, ← mul_assoc, hC]
    ring
  apply (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mp
  change Irreducible (e (cuspBranchPoly (k := k)))
  rw [he, irreducible_isUnit_mul (h27.map Polynomial.C)]
  exact cusp_quad (4 / 27 : k) (by norm_num)

omit [CharZero k] in
private theorem double_smooth (g : MvPolynomial (Fin 2) k) (a b : k) :
    isSmoothSurfaceAt (doubleCoverPoly g) ![a, b, 0] ↔ isSmoothCurveAt g ![a, b] := by
  have h0 : (pderiv (0 : Fin 3)) (rename Fin.castSucc g) =
      rename Fin.castSucc (pderiv 0 g) := pderiv_rename (Fin.castSucc_injective 2) 0 g
  have h1 : (pderiv (1 : Fin 3)) (rename Fin.castSucc g) =
      rename Fin.castSucc (pderiv 1 g) := pderiv_rename (Fin.castSucc_injective 2) 1 g
  have h2 : (pderiv (2 : Fin 3)) (rename Fin.castSucc g) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨j, _, hj⟩ := mem_vars_rename _ _ h
    fin_cases j <;> contradiction
  have hp : (![a, b, 0] : Fin 3 → k) ∘ Fin.castSucc = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  simp [isSmoothSurfaceAt, isSmoothCurveAt, doubleCoverPoly, h0, h1, h2,
    eval_rename, hp]

end OMA.Aux_mo_304890

open OMA.S_mo_304890 OMA.Aux_mo_304890 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_304890.main := by
  refine ⟨?_, ?_⟩
  · intro k _ _
    refine ⟨⟨?_, ?_, ?_, sqFinite, sqJac, ?_, ?_, ?_⟩,
      ⟨?_, ?_, vietaFinite, vietaJac, ?_, cusp_irred, ?_, ?_⟩, ?_⟩
    · intro x h
      funext i
      have hh := congrFun h i
      have hsq : x i ^ 2 = 0 := by simpa [sqProjMap] using hh
      simpa using hsq
    · intro c x
      funext i
      simp [sqProjMap, mul_pow]
    · apply inj_of_jac
      rw [sqJac]
      intro h
      have hh := congrArg (eval (![1, 1] : Fin 2 → k)) h
      norm_num at hh
    · intro p
      rw [sqJac]
      simp [sqBranchPoly, sqAffineMap, mul_eq_zero]
    · simp [isSingularCurveAt, sqBranchPoly]
    · simp [hessianMatrix, sqBranchPoly, Matrix.det_fin_two]
    · intro x hx σ
      have hs := Equiv.sum_comp σ x
      have hq := Equiv.sum_comp σ (fun i => (x i)^2)
      have hp := Equiv.prod_comp σ x
      simp [Fin.sum_univ_three] at hs hq
      simp [Fin.prod_univ_three] at hp
      have hy : x (σ 0) + x (σ 1) + x (σ 2) = 0 := hs.trans hx
      have hxx : x 2 = -(x 0 + x 1) := by linear_combination hx
      have hyy : x (σ 2) = -(x (σ 0) + x (σ 1)) := by linear_combination hy
      rw [hxx, hyy] at hq hp
      funext i
      fin_cases i
      · simp [vietaAffineMap]
        linear_combination -hq / 2
      · simp [vietaAffineMap]
        linear_combination -hp
    · apply inj_of_jac
      rw [vietaJac]
      intro h
      have hh := congrArg (eval (![1, 2] : Fin 2 → k)) h
      norm_num at hh
    · rw [vietaJac]
      simp only [vietaCoverHom, cuspBranchPoly, map_add, map_mul, map_pow, map_ofNat, aeval_X]
      simp [vietaAffineMap]
      ring
    · simp [isSingularCurveAt, cuspBranchPoly]
    · simp [hessianMatrix, cuspBranchPoly, Matrix.det_fin_two]
    · exact double_smooth
  · constructor
    · simp [isSmoothSurfaceAt, delPezzoChar2Poly, Fin.isValue]
    · simp [isSingularCurveAt, sqBranchPoly]
