import OMAStatements.S_mo_281165

open Matrix
open scoped BigOperators RealInnerProductSpace

namespace Mo281165Proof

private lemma leastGain_le_eigenvalue {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) (k : Fin d) :
    OMA.S_mo_281165.leastGain B ≤ hB.isHermitian.eigenvalues k := by
  let b := hB.isHermitian.eigenvectorBasis
  have hnorm1 : ‖b k‖ = 1 := b.orthonormal.1 k
  have heig_nonneg : 0 ≤ hB.isHermitian.eigenvalues k := hB.eigenvalues_nonneg k
  have hmul : B.toEuclideanLin (b k) = (hB.isHermitian.eigenvalues k) • (b k) := by
    apply (WithLp.ofLp_injective 2)
    simpa [Matrix.toLpLin_apply] using hB.isHermitian.mulVec_eigenvectorBasis k
  have hnorm_Bk : ‖B.toEuclideanLin (b k)‖ = hB.isHermitian.eigenvalues k := by
    rw [hmul, norm_smul, hnorm1, mul_one, Real.norm_eq_abs, abs_of_nonneg heig_nonneg]
  refine csInf_le ⟨0, ?_⟩ ⟨b k, hnorm1, hnorm_Bk.symm⟩
  rintro r ⟨x, _, rfl⟩
  exact norm_nonneg _

private lemma leastGain_mul_norm_sq_le {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    OMA.S_mo_281165.leastGain B * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (B *ᵥ x.ofLp) := by
  let b := hB.isHermitian.eigenvectorBasis
  have hinner : dotProduct x.ofLp (B *ᵥ x.ofLp) = ⟪x, B.toEuclideanLin x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply]
    exact dotProduct_comm _ _
  rw [hinner]
  have hdecomp : x = ∑ k : Fin d, ⟪b k, x⟫ • b k := (b.sum_repr' x).symm
  have hmul_b : ∀ k : Fin d, B.toEuclideanLin (b k) = (hB.isHermitian.eigenvalues k) • (b k) := fun k => by
    apply (WithLp.ofLp_injective 2)
    simpa [Matrix.toLpLin_apply] using hB.isHermitian.mulVec_eigenvectorBasis k
  have hBx : B.toEuclideanLin x = ∑ k : Fin d, (hB.isHermitian.eigenvalues k * ⟪b k, x⟫) • b k := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hmul_b k, smul_smul, mul_comm]
  have hquad : ⟪x, B.toEuclideanLin x⟫ = ∑ k : Fin d, hB.isHermitian.eigenvalues k * ⟪b k, x⟫ ^ 2 := by
    conv_lhs => rw [hBx]; rw [hdecomp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow,
        ← hdecomp]
      simp [sq]; ring
    · intro j _ hjk
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hjk.symm]
      simp
    · simp
  have hnorm_sq : ‖x‖ ^ 2 = ∑ k : Fin d, ⟪b k, x⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hdecomp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
      simp [sq]
    · intro j _ hjk
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hjk.symm]
      simp
    · simp
  rw [hquad, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (leastGain_le_eigenvalue hB k) (sq_nonneg _)

end Mo281165Proof

open Mo281165Proof in
theorem OMA.solution : type_of% @OMA.S_mo_281165.main := by
  intro n d A side hHerm hDiag hBip hCond
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hCond ⊢
  refine ⟨hHerm, ?_⟩
  intro x
  let xv : Fin n → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun a => x (i, a))
  let w : Fin n → ℝ := fun i => if side i then ‖xv i‖ else -‖xv i‖
  have hw_nonneg : 0 ≤ dotProduct (star w) (OMA.S_mo_281165.condensed A *ᵥ w) := hCond.2 w
  have hexp_A : dotProduct (star x) (A *ᵥ x) =
      ∑ i : Fin n, ∑ j : Fin n, dotProduct (xv i).ofLp (OMA.S_mo_281165.block A i j *ᵥ (xv j).ofLp) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [OMA.S_mo_281165.block, Matrix.submatrix_apply, xv]
  have hexp_C : dotProduct (star w) (OMA.S_mo_281165.condensed A *ᵥ w) =
      ∑ i : Fin n, ∑ j : Fin n, w i * (OMA.S_mo_281165.condensed A i j * w j) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  rw [hexp_A]
  rw [hexp_C] at hw_nonneg
  refine le_trans hw_nonneg (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · subst hij
    have hw2 : w i * w i = ‖xv i‖ ^ 2 := by
      dsimp only [w]; split_ifs <;> ring
    have heq : w i * (OMA.S_mo_281165.condensed A i i * w i) =
        OMA.S_mo_281165.leastGain (OMA.S_mo_281165.block A i i) * ‖xv i‖ ^ 2 := by
      simp only [OMA.S_mo_281165.condensed, ↓reduceIte]
      rw [← hw2]; ring
    rw [heq]
    exact leastGain_mul_norm_sq_le (hDiag i) (xv i)
  · by_cases hside : side i = side j
    · have hzero : OMA.S_mo_281165.block A i j = 0 := hBip i j hij hside
      simp [OMA.S_mo_281165.condensed, hij, hzero]
    · have hw_mul : w i * w j = -(‖xv i‖ * ‖xv j‖) := by
        dsimp only [w]
        cases hi : side i <;> cases hj : side j
        · exact absurd (hi.trans hj.symm) hside
        · simp
        · simp
        · exact absurd (hi.trans hj.symm) hside
      have hinner : dotProduct (xv i).ofLp (OMA.S_mo_281165.block A i j *ᵥ (xv j).ofLp) =
          ⟪xv i, (OMA.S_mo_281165.block A i j).toEuclideanLin (xv j)⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, Matrix.toLpLin_apply]
        exact dotProduct_comm _ _
      have hcs : -(‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ *
            (‖xv i‖ * ‖xv j‖)) ≤
          ⟪xv i, (OMA.S_mo_281165.block A i j).toEuclideanLin (xv j)⟫ := by
        have h1 := abs_real_inner_le_norm (xv i) ((OMA.S_mo_281165.block A i j).toEuclideanLin (xv j))
        have h2 := (OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap.le_opNorm (xv j)
        have h3 : ‖xv i‖ * ‖(OMA.S_mo_281165.block A i j).toEuclideanLin (xv j)‖ ≤
            ‖xv i‖ * (‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ * ‖xv j‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        have h4 := (abs_le.mp (h1.trans h3)).1
        linarith
      rw [hinner]
      simp only [OMA.S_mo_281165.condensed, hij, ↓reduceIte]
      have hlhs : w i * (‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ * w j) =
          -(‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ * (‖xv i‖ * ‖xv j‖)) := by
        calc w i * (‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ * w j)
            = ‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ * (w i * w j) := by ring
          _ = -(‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ * (‖xv i‖ * ‖xv j‖)) := by
                rw [hw_mul]; ring
      rw [hlhs]
      exact hcs
