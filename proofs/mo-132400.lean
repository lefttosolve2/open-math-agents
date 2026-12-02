import OMAStatements.S_mo_132400

/-!
Przemyslaw Chojecki's distinct-diagonal condition gives simple roots of the
residual characteristic polynomial. Hensel's lemma lifts these roots, and
Cramer's rule gives an eigenbasis whose reduction has an invertible determinant.
-/

namespace OMA.Mo132400

open IsLocalRing Matrix Polynomial

private theorem lift_simple_root {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (f : R[X]) (hf : f.Monic) (a : ResidueField R)
    (ha : (f.map (residue R)).eval a = 0) (hs : (f.map (residue R)).derivative.eval a ≠ 0) :
    ∃ r : R, f.IsRoot r ∧ residue R r = a := by
  obtain ⟨a₀, rfl⟩ := residue_surjective (R := R) a
  have hzero : f.eval a₀ ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).1
    simpa only [eval_map, eval₂_at_apply] using ha
  have hunit : IsUnit (residue R (f.derivative.eval a₀)) := by
    apply isUnit_iff_ne_zero.mpr
    simpa only [derivative_map, eval_map, eval₂_at_apply] using hs
  obtain ⟨r, hr, hres⟩ :=
    HenselianRing.is_henselian (I := maximalIdeal R) f hf a₀ hzero hunit
  exact ⟨r, hr, Ideal.Quotient.eq.mpr hres⟩

private theorem eval_prod_linear_factors {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (ha : Function.Injective a) (i : Fin n) :
    let f : K[X] := ∏ j, (X - C (a j))
    f.eval (a i) = 0 ∧ f.derivative.eval (a i) ≠ 0 := by
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (a j)) (Finset.mem_univ i)]
  constructor
  · simp
  · simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hj).symm)

private theorem isUnit_of_residue_det_ne_zero {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (h : ((residue R).mapMatrix A).det ≠ 0) :
    IsUnit A := by
  apply (isUnit_iff_isUnit_det A).2
  apply (residue_ne_zero_iff_isUnit _).1
  rwa [RingHom.map_det]

private theorem lift_matrix_unit {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (P : (Matrix (Fin n) (Fin n) (ResidueField R))ˣ) :
    ∃ L : (Matrix (Fin n) (Fin n) R)ˣ, Units.map (residue R).mapMatrix.toMonoidHom L = P := by
  choose a ha using fun i j => residue_surjective (P.val i j)
  let A : Matrix (Fin n) (Fin n) R := Matrix.of a
  have hA : (residue R).mapMatrix A = P.val := Matrix.ext ha
  have hu : IsUnit A := isUnit_of_residue_det_ne_zero A (by
    rw [hA]
    exact ((isUnit_iff_isUnit_det _).1 P.isUnit).ne_zero)
  obtain ⟨L, hL⟩ := hu
  refine ⟨L, Units.ext ?_⟩
  change (residue R).mapMatrix L.val = P.val
  rw [hL, hA]

private theorem map_cramer_single {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    f (A.cramer (Pi.single j 1) i) = (f.mapMatrix A).cramer (Pi.single j 1) i := by
  have hsingle : (f ∘ Pi.single j (1 : R)) = Pi.single j (1 : S) := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [cramer_apply, cramer_apply, RingHom.map_det, RingHom.mapMatrix_apply, map_updateCol, hsingle]
  rfl

private theorem cramer_single_of_upper_triangular {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) {i j : Fin n} (hji : j ≤ i) :
    A.cramer (Pi.single j 1) i =
      (Pi.single j 1 : Fin n → R) i * ∏ k ∈ Finset.univ.erase i, A k k := by
  have htri : (A.updateCol i (Pi.single j 1)).IsUpperTriangular := by
    intro k l hlk
    change l < k at hlk
    by_cases hl : l = i
    · subst l
      rw [updateCol_self, Pi.single_eq_of_ne (ne_of_gt (hji.trans_lt hlk))]
    · rw [updateCol_ne hl, hA hlk]
  rw [cramer_apply, det_of_isUpperTriangular htri,
    ← Finset.mul_prod_erase Finset.univ (fun k => A.updateCol i (Pi.single j 1) k k)
      (Finset.mem_univ i), updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => updateCol_ne (Finset.ne_of_mem_erase hk)

private theorem diagonalize_of_upper_triangular_reduction {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (U : Matrix (Fin n) (Fin n) (ResidueField R)) (hA : (residue R).mapMatrix A = U)
    (hU : U.IsUpperTriangular) (hd : Function.Injective fun i => U i i) :
    ∃ (Q : (Matrix (Fin n) (Fin n) R)ˣ) (r : Fin n → R),
      A * Q.val = Q.val * diagonal r := by
  have hpoly : A.charpoly.map (residue R) = ∏ j, (X - C (U j j)) := by
    rw [← charpoly_map, ← RingHom.mapMatrix_apply, hA, charpoly_of_isUpperTriangular U hU]
  have hlift (i : Fin n) : ∃ r : R, A.charpoly.IsRoot r ∧ residue R r = U i i := by
    obtain ⟨hroot, hderiv⟩ := eval_prod_linear_factors (fun j => U j j) hd i
    apply lift_simple_root _ (charpoly_monic A)
    · rwa [hpoly]
    · rwa [hpoly]
  choose r hr hres using hlift

  -- The j-th column of B is the j-th adjugate column at the lifted root r j.
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
    (scalar (Fin n) (r j) - A).cramer (Pi.single j 1) i
  have hB (i j : Fin n) : (residue R).mapMatrix B i j =
      (scalar (Fin n) (U j j) - U).cramer (Pi.single j 1) i := by
    change residue R ((scalar (Fin n) (r j) - A).cramer (Pi.single j 1) i) = _
    rw [map_cramer_single, map_sub, hA]
    have hscalar : (residue R).mapMatrix (scalar (Fin n) (r j)) = scalar (Fin n) (U j j) := by
      simp only [RingHom.mapMatrix_apply, scalar_apply, diagonal_map (map_zero _), hres j]
    rw [hscalar]
  have htri (j : Fin n) : (scalar (Fin n) (U j j) - U).IsUpperTriangular :=
    (blockTriangular_diagonal _).sub hU
  have htriB : ((residue R).mapMatrix B).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    rw [hB, cramer_single_of_upper_triangular (htri j) hji.le,
      Pi.single_eq_of_ne (ne_of_gt hji), zero_mul]
  have hdet : ((residue R).mapMatrix B).det ≠ 0 := by
    rw [det_of_isUpperTriangular htriB]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [hB, cramer_single_of_upper_triangular (htri i) le_rfl]
    simp only [Pi.single_eq_same, one_mul, Matrix.sub_apply, scalar_apply, diagonal_apply_eq]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hd.ne (Finset.ne_of_mem_erase hj).symm)
  have hker (j : Fin n) : (scalar (Fin n) (r j) - A) *ᵥ (fun i => B i j) = 0 := by
    change _ *ᵥ ((scalar (Fin n) (r j) - A).cramer (Pi.single j 1)) = 0
    rw [mulVec_cramer, ← eval_charpoly, (hr j).eq_zero, zero_smul]
  obtain ⟨Q, hQ⟩ := isUnit_of_residue_det_ne_zero B hdet
  refine ⟨Q, r, ?_⟩
  rw [hQ]
  ext i j
  rw [mul_diagonal]
  change (A *ᵥ (fun k => B k j)) i = B i j * r j
  have h := hker j
  rw [sub_mulVec, scalar_apply, diagonal_const_mulVec, sub_eq_zero] at h
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun h.symm i

end OMA.Mo132400

open IsLocalRing OMA.Mo132400 in
theorem OMA.solution : type_of% @OMA.S_mo_132400.main := by
  intro R _ _ _ _ _ n M _ hres
  obtain ⟨P, U, hU, hd, hM⟩ := hres
  obtain ⟨L, hL⟩ := lift_matrix_unit P
  let A := (L⁻¹).val * M.val * L.val
  have hLval : (residue R).mapMatrix L.val = P.val := congrArg Units.val hL
  have hLinv : (residue R).mapMatrix (L⁻¹).val = (P⁻¹).val :=
    congrArg (fun V => (V⁻¹).val) hL
  have hA : (residue R).mapMatrix A = U := by
    simp only [A, map_mul, hLval, hLinv, hM, mul_assoc, Units.inv_mul_cancel_left,
      Units.inv_mul, mul_one]
  obtain ⟨Q, r, hdiag⟩ := diagonalize_of_upper_triangular_reduction A U hA hU hd
  refine ⟨L * Q, r, (Units.eq_mul_inv_iff_mul_eq (L * Q)).2 ?_⟩
  have hML : M.val * L.val = L.val * A := by
    simp only [A, ← mul_assoc, Units.mul_inv, one_mul]
  change M.val * (L.val * Q.val) = (L.val * Q.val) * Matrix.diagonal r
  calc
    M.val * (L.val * Q.val) = (M.val * L.val) * Q.val := (mul_assoc _ _ _).symm
    _ = L.val * (A * Q.val) := by rw [hML, mul_assoc]
    _ = (L.val * Q.val) * Matrix.diagonal r := by rw [hdiag, mul_assoc]
