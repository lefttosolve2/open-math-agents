import OMAStatements.S_arxiv_2608_22730

namespace OMA.P_arxiv_2608_22730
open OMA.S_arxiv_2608_22730
open scoped Matrix

theorem solution : ∀ (d : ℕ), (d = 2 ∨ d = 3) →
    ∀ (T : Affine.Simplex ℝ (Fin d → ℝ) d) (A : Matrix (Fin d) (Fin d) ℝ),
      A ∈ Submodule.span ℝ (edgeTensors T) ↔ A.IsSymm := by
  intro d _ T A
  constructor
  · intro hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨i, j, _, rfl⟩
      ext a b
      simp [Matrix.vecMulVec_apply, mul_comm]
    · exact Matrix.isSymm_zero
    · intro X Y _ _ hX hY
      exact hX.add hY
    · intro c X _ hX
      exact hX.smul c
  · intro hAsymm
    let v : Fin d → (Fin d → ℝ) := fun k => T.points k.succ - T.points 0
    have hv_li : LinearIndependent ℝ v := by
      have hind := T.independent
      rw [affineIndependent_iff_linearIndependent_vsub ℝ T.points (0 : Fin (d + 1))] at hind
      let e : Fin d ≃ {i : Fin (d + 1) // i ≠ 0} :=
        { toFun := fun k => ⟨k.succ, Fin.succ_ne_zero k⟩
          invFun := fun i => i.1.pred i.2
          left_inv := fun k => Fin.pred_succ k
          right_inv := fun i => Subtype.ext (Fin.succ_pred i.1 i.2) }
      have hcomp : v = (fun i : {i : Fin (d + 1) // i ≠ 0} => T.points i.1 -ᵥ T.points 0) ∘ e := rfl
      rw [hcomp]
      exact hind.comp e e.injective
    let P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a k => v k a
    have hP_det : IsUnit P.det := by
      have hker : LinearMap.ker (Matrix.mulVecLin P) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        rw [LinearMap.mem_ker] at hx
        have hlin : ∑ k : Fin d, x k • v k = 0 := by
          funext a
          have ha := congrFun hx a
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, P, mul_comm] using ha
        funext k
        exact Fintype.linearIndependent_iff.mp hv_li x hlin k
      have hinj : Function.Injective (Matrix.mulVecLin P) := LinearMap.ker_eq_bot.mp hker
      have hdet_ne : P.det ≠ 0 := by
        intro h0
        have := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        obtain ⟨x, hxne, hx0⟩ := this
        exact hxne (hinj (by simpa [Matrix.mulVecLin_apply] using hx0))
      exact isUnit_iff_ne_zero.mpr hdet_ne
    have hP_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
    have hP_invT : (P⁻¹)ᵀ * Pᵀ = 1 := by
      rw [← Matrix.transpose_mul, hP_inv, Matrix.transpose_one]
    have hv_diag : ∀ k : Fin d, Matrix.vecMulVec (v k) (v k) ∈ Submodule.span ℝ (edgeTensors T) := by
      intro k
      exact Submodule.subset_span ⟨k.succ, 0, Fin.succ_ne_zero k, rfl⟩
    have hv_symm : ∀ k l : Fin d,
        Matrix.vecMulVec (v k) (v l) + Matrix.vecMulVec (v l) (v k) ∈
          Submodule.span ℝ (edgeTensors T) := by
      intro k l
      by_cases hkl : k = l
      · subst hkl
        exact Submodule.add_mem _ (hv_diag k) (hv_diag k)
      · have hdiff : Matrix.vecMulVec (v k - v l) (v k - v l) ∈ Submodule.span ℝ (edgeTensors T) := by
          refine Submodule.subset_span ⟨k.succ, l.succ, fun h => hkl (Fin.succ_injective _ h), ?_⟩
          have heq : T.points k.succ - T.points l.succ = v k - v l := by
            dsimp only [v]; abel
          rw [heq]
        have hpol : Matrix.vecMulVec (v k) (v l) + Matrix.vecMulVec (v l) (v k) =
            Matrix.vecMulVec (v k) (v k) + Matrix.vecMulVec (v l) (v l) -
              Matrix.vecMulVec (v k - v l) (v k - v l) := by
          ext a b
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.sub_apply]
          ring
        rw [hpol]
        exact Submodule.sub_mem _ (Submodule.add_mem _ (hv_diag k) (hv_diag l)) hdiff
    let B : Matrix (Fin d) (Fin d) ℝ := P⁻¹ * A * P⁻¹ᵀ
    have hBsymm : B.IsSymm := by
      change Bᵀ = B
      dsimp only [B]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hAsymm.eq, Matrix.mul_assoc]
    have hA_eq : A = P * B * Pᵀ := by
      dsimp only [B]
      calc A = 1 * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (P * P⁻¹) * A * (P⁻¹ᵀ * Pᵀ) := by rw [hP_inv, hP_invT]
        _ = P * (P⁻¹ * A * P⁻¹ᵀ) * Pᵀ := by simp only [Matrix.mul_assoc]
    have hA_expand : A = ∑ k : Fin d, ∑ l : Fin d,
        ((1 / 2 : ℝ) * B k l) • (Matrix.vecMulVec (v k) (v l) + Matrix.vecMulVec (v l) (v k)) := by
      ext a b
      rw [hA_eq]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
      have h1 : ∑ k : Fin d, ∑ l : Fin d, (1 / 2 : ℝ) * B k l * (v k a * v l b + v l a * v k b) =
          (1 / 2 : ℝ) * (∑ k : Fin d, ∑ l : Fin d, B k l * v k a * v l b) +
          (1 / 2 : ℝ) * (∑ k : Fin d, ∑ l : Fin d, B k l * v l a * v k b) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have h2 : ∑ k : Fin d, ∑ l : Fin d, B k l * v l a * v k b =
          ∑ k : Fin d, ∑ l : Fin d, B k l * v k a * v l b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have hsym : B l k = B k l := congrFun (congrFun hBsymm.eq k) l
        rw [hsym]
      rw [h1, h2]
      have h3 : ∑ j : Fin d, (∑ i : Fin d, v i a * B i j) * v j b =
          ∑ k : Fin d, ∑ l : Fin d, B k l * v k a * v l b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [h3]
      ring
    rw [hA_expand]
    exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (hv_symm k l)

end OMA.P_arxiv_2608_22730

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730.main := OMA.P_arxiv_2608_22730.solution
