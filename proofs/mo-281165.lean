import OMAStatements.S_mo_281165

open Matrix Finset WithLp OMA.S_mo_281165
open scoped RealInnerProductSpace

namespace OMA.X_mo_281165

private theorem diag_bound {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) :
    leastGain B * ‖v‖^2 ≤ v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
  classical
  let l := leastGain B
  have hl (i : Fin d) : l ≤ hB.1.eigenvalues i := by
    let w := hB.1.eigenvectorBasis i
    have hw : ‖w‖ = 1 := hB.1.eigenvectorBasis.orthonormal.1 i
    have he : B.toEuclideanLin w = hB.1.eigenvalues i • w := by
      apply WithLp.ofLp_injective
      rw [Matrix.ofLp_toLpLin,WithLp.ofLp_smul]
      exact hB.1.mulVec_eigenvectorBasis i
    change leastGain B ≤ _
    unfold leastGain
    apply csInf_le (show BddBelow {r | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 ∧ r = ‖B.toEuclideanLin x‖}
      from ⟨0,by
        rintro r ⟨x,hx,hr⟩
        change 0 ≤ r
        rw [hr]
        exact norm_nonneg _⟩)
    refine ⟨w,hw,?_⟩
    rw [he,norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_nonneg (hB.eigenvalues_nonneg i)]
  let U := hB.1.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
  let D := diagonal hB.1.eigenvalues
  have hD : B = f D := hB.1.spectral_theorem
  have hshift : B-l • 1 = f (diagonal (fun i => hB.1.eigenvalues i-l)) := by
    have hdiag : diagonal (fun i => hB.1.eigenvalues i-l) = D-l • 1 := by
      ext i j
      by_cases h : i=j <;> simp [D,Matrix.diagonal,Matrix.one_apply,h]
    rw [hdiag,map_sub,map_smul,map_one,← hD]
  have hps : (B-l • 1).PosSemidef := by
    have hd : (diagonal (fun i => hB.1.eigenvalues i-l)).PosSemidef :=
      posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hl i))
    rw [hshift]
    exact hd.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℝ)
  have hn : v.ofLp ⬝ᵥ v.ofLp = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  have h := hps.dotProduct_mulVec_nonneg v.ofLp
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,hn] at h
  exact sub_nonneg.mp h

private theorem cross_bound {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    -‖B.toEuclideanLin.toContinuousLinearMap‖*‖u‖*‖v‖ ≤ u.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
  let L := B.toEuclideanLin.toContinuousLinearMap
  have he : ⟪u,L v⟫ = u.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm] <;> rfl
  have hnorm : ‖⟪u,L v⟫‖ ≤ ‖u‖*(‖L‖*‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _))
  rw [← he]
  change -‖L‖*‖u‖*‖v‖ ≤ ⟪u,L v⟫
  rw [show -‖L‖*‖u‖*‖v‖ = -(‖u‖*(‖L‖*‖v‖)) by ring]
  exact (neg_le_neg hnorm).trans (by rw [Real.norm_eq_abs]; exact neg_abs_le _)

end OMA.X_mo_281165

open OMA.X_mo_281165

theorem OMA.solution : type_of% @OMA.S_mo_281165.main := by
  classical
  intro n d A side hA hdiag hside hc
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro x
  let v (i : Fin n) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun a => x (i,a))
  let z (i : Fin n) := if side i then ‖v i‖ else -‖v i‖
  have hle (i j : Fin n) : z i * ((condensed A) i j * z j) ≤
      (v i).ofLp ⬝ᵥ ((block A i j) *ᵥ (v j).ofLp) := by
    by_cases hij : i=j
    · subst j
      unfold condensed
      rw [if_pos rfl]
      have hz : z i * (leastGain (block A i i)*z i) = leastGain (block A i i)*‖v i‖^2 := by
        cases h : side i <;> simp only [z,h,Bool.false_eq_true,if_false,if_true] <;> ring
      rw [hz]
      exact diag_bound _ (hdiag i) (v i)
    · unfold condensed
      rw [if_neg hij]
      by_cases h : side i=side j
      · have he := hside i j hij h
        simp [he]
      · have hz : z i*z j = -(‖v i‖*‖v j‖) := by
          cases hi : side i <;> cases hj : side j <;> simp_all [z]
        have he : z i*(‖(block A i j).toEuclideanLin.toContinuousLinearMap‖*z j) =
            -‖(block A i j).toEuclideanLin.toContinuousLinearMap‖*‖v i‖*‖v j‖ := by
          rw [show z i*(‖(block A i j).toEuclideanLin.toContinuousLinearMap‖*z j) =
            ‖(block A i j).toEuclideanLin.toContinuousLinearMap‖*(z i*z j) by ring,hz]
          ring
        rw [he]
        exact cross_bound _ _ _
  have hAq : star x ⬝ᵥ (A *ᵥ x) =
      ∑ i, ∑ j, (v i).ofLp ⬝ᵥ ((block A i j) *ᵥ (v j).ofLp) := by
    simp only [star_trivial,dotProduct,mulVec,Fintype.sum_prod_type,mul_sum,block,submatrix_apply,v,ofLp_toLp]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  have hCq : star z ⬝ᵥ (condensed A *ᵥ z) = ∑ i, ∑ j, z i*((condensed A) i j*z j) := by
    simp only [star_trivial,dotProduct,mulVec,mul_sum]
  rw [hAq]
  have h0 := hc.dotProduct_mulVec_nonneg z
  rw [hCq] at h0
  exact h0.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hle i j)
