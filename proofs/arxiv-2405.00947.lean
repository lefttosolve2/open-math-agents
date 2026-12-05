import OMAStatements.S_arxiv_2405_00947

open scoped InnerProductSpace Matrix

namespace OMA.S_arxiv_2405_00947

private lemma inner_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Vec n) (v : Vec m) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, Mᵀ.toEuclideanLin v⟫_ℝ := by
  change ⟪Matrix.toLpLin 2 2 M u, v⟫_ℝ = ⟪u, Matrix.toLpLin 2 2 Mᵀ v⟫_ℝ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma hasGradientAt_quad {m n : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (hS : Sᵀ = S)
    (c : Vec m) (M : Matrix (Fin m) (Fin n) ℝ) (x₀ : Vec n) :
    HasGradientAt
      (fun x : Vec n => ⟪c + M.toEuclideanLin x, S.toEuclideanLin (c + M.toEuclideanLin x)⟫_ℝ)
      ((2 : ℝ) • Mᵀ.toEuclideanLin (S.toEuclideanLin (c + M.toEuclideanLin x₀))) x₀ := by
  let T : Vec n →L[ℝ] Vec m := M.toEuclideanLin.toContinuousLinearMap
  let Q : Vec m →L[ℝ] Vec m := S.toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun x : Vec n => c + T x) T x₀ := by
    have h := (hasFDerivAt_const c x₀).add T.hasFDerivAt
    rw [zero_add] at h
    exact h
  have h2 : HasFDerivAt (fun x : Vec n => Q (c + T x)) (Q.comp T) x₀ :=
    Q.hasFDerivAt.comp x₀ h1
  have h3 := h1.inner ℝ h2
  rw [hasGradientAt_iff_hasFDerivAt]
  refine Eq.mp ?_ h3
  congr 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    LinearMap.coe_toContinuousLinearMap', T, Q]
  set b₀ : Vec m := c + M.toEuclideanLin x₀
  have hsym : ⟪b₀, S.toEuclideanLin (M.toEuclideanLin h)⟫_ℝ =
      ⟪M.toEuclideanLin h, S.toEuclideanLin b₀⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin, hS]
  have hadj : ⟪M.toEuclideanLin h, S.toEuclideanLin b₀⟫_ℝ =
      ⟪Mᵀ.toEuclideanLin (S.toEuclideanLin b₀), h⟫_ℝ := by
    rw [inner_toEuclideanLin, real_inner_comm]
  rw [inner_smul_left, conj_trivial, hsym, hadj]
  ring

end OMA.S_arxiv_2405_00947

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  constructor
  · have hLt : Lᵀ = L := by
      have hH : Lᴴ = L := hL.isHermitian
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH
    have hq := OMA.S_arxiv_2405_00947.hasGradientAt_quad L hLt B₁ B₂ 0
    rw [map_zero, add_zero] at hq
    exact hq
  · have hdt : (Matrix.diagonal β)ᵀ = Matrix.diagonal β := Matrix.diagonal_transpose β
    have hq := OMA.S_arxiv_2405_00947.hasGradientAt_quad (Matrix.diagonal β) hdt (-demand)
      (1 : Matrix (Fin n) (Fin n) ℝ) current
    have h1 : ∀ x : OMA.S_arxiv_2405_00947.Vec n,
        (-demand) + (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x - demand := by
      intro x
      ext i
      simp [sub_eq_neg_add]
    have hfun : (fun x : OMA.S_arxiv_2405_00947.Vec n =>
        ⟪(-demand) + (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x,
          (Matrix.diagonal β).toEuclideanLin
            ((-demand) + (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x)⟫_ℝ) =
        OMA.S_arxiv_2405_00947.incentiveObjective β demand := by
      funext x
      simp only [h1, OMA.S_arxiv_2405_00947.incentiveObjective]
    have hgrad : (2 : ℝ) •
        (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ.toEuclideanLin
          ((Matrix.diagonal β).toEuclideanLin
            ((-demand) + (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin current)) =
        (2 : ℝ) • (Matrix.diagonal β).toEuclideanLin (current - demand) := by
      rw [h1, Matrix.transpose_one]
      congr 1
      ext i
      simp
    rwa [hfun, hgrad] at hq
