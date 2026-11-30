import OMAStatements.S_arxiv_2608_22730

open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730.main := by
  intro d _ T A
  constructor
  · -- Span of symmetric matrices is symmetric
    intro hA
    let symmSub : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
      { carrier := {M | M.IsSymm}
        zero_mem' := Matrix.transpose_zero
        add_mem' := fun {X Y} hX hY => by
          show (X + Y)ᵀ = X + Y
          rw [Matrix.transpose_add, hX, hY]
        smul_mem' := fun c {X} hX => by
          show (c • X)ᵀ = c • X
          rw [Matrix.transpose_smul, hX] }
    have hle : Submodule.span ℝ (OMA.S_arxiv_2608_22730.edgeTensors T) ≤ symmSub := by
      rw [Submodule.span_le]
      rintro M ⟨i, j, _, rfl⟩
      ext r s
      simp [Matrix.vecMulVec_apply, mul_comm]
    exact hle hA
  · -- Any symmetric matrix lies in the span of edgeTensors T
    intro hsymm
    let v : Fin d → (Fin d → ℝ) := fun k => T.points k.succ - T.points 0
    have hli_sub : LinearIndependent ℝ (fun i : {x : Fin (d + 1) // x ≠ 0} =>
        T.points i -ᵥ T.points 0) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ T.points (0 : Fin (d + 1))).mp T.independent
    have hli : LinearIndependent ℝ v := by
      have hinj : Function.Injective (fun k : Fin d => (⟨k.succ, Fin.succ_ne_zero k⟩ :
          {x : Fin (d + 1) // x ≠ 0})) := by
        intro a b hab
        exact Fin.succ_injective _ (congrArg Subtype.val hab)
      exact hli_sub.comp (fun k : Fin d => ⟨k.succ, Fin.succ_ne_zero k⟩) hinj
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r k => v k r
    have hdet : M.det ≠ 0 := by
      intro h0
      obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      apply hc_ne
      have hsum : ∑ k : Fin d, c k • v k = 0 := by
        ext r
        have hr := congrFun hc_zero r
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hr
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simpa [mul_comm] using hr
      ext k
      exact Fintype.linearIndependent_iff.mp hli c hsum k
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    let B : Matrix (Fin d) (Fin d) ℝ := M⁻¹ * A * M⁻¹ᵀ
    have hB_symm : B.IsSymm := by
      show Bᵀ = B
      dsimp only [B]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hsymm, Matrix.mul_assoc]
    have hA_eq : M * B * Mᵀ = A := by
      dsimp only [B]
      calc M * (M⁻¹ * A * M⁻¹ᵀ) * Mᵀ
          = (M * M⁻¹) * A * (M⁻¹ᵀ * Mᵀ) := by simp [Matrix.mul_assoc]
        _ = 1 * A * 1 := by
            rw [Matrix.mul_nonsing_inv M hunit, ← Matrix.transpose_mul,
              Matrix.mul_nonsing_inv M hunit, Matrix.transpose_one]
        _ = A := by simp
    have hA_sum : A = ∑ k : Fin d, ∑ l : Fin d,
        ((1 / 2 : ℝ) * B k l) •
          (Matrix.vecMulVec (v k) (v l) + Matrix.vecMulVec (v l) (v k)) := by
      rw [← hA_eq]
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      have h1 : (M * B * Mᵀ) r s = ∑ k : Fin d, ∑ l : Fin d, B k l * (v k r * v l s) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      have h2 : ∑ k : Fin d, ∑ l : Fin d, B k l * (v l r * v k s) =
          ∑ k : Fin d, ∑ l : Fin d, B k l * (v k r * v l s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have hBl : B l k = B k l := congrFun (congrFun hB_symm k) l
        rw [hBl]
      have hsplit : ∑ k : Fin d, ∑ l : Fin d,
          (1 / 2 : ℝ) * B k l * (v k r * v l s + v l r * v k s) =
          (1 / 2 : ℝ) * (∑ k : Fin d, ∑ l : Fin d, B k l * (v k r * v l s)) +
          (1 / 2 : ℝ) * (∑ k : Fin d, ∑ l : Fin d, B k l * (v l r * v k s)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [h1, hsplit, h2]
      ring
    rw [hA_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ ?_
    have hdiag : ∀ i : Fin d,
        Matrix.vecMulVec (v i) (v i) ∈ Submodule.span ℝ (OMA.S_arxiv_2608_22730.edgeTensors T) := by
      intro i
      exact Submodule.subset_span ⟨i.succ, 0, Fin.succ_ne_zero i, rfl⟩
    by_cases hkl : k = l
    · subst hkl
      exact Submodule.add_mem _ (hdiag k) (hdiag k)
    · have hdiff : Matrix.vecMulVec (v k - v l) (v k - v l) ∈
          Submodule.span ℝ (OMA.S_arxiv_2608_22730.edgeTensors T) := by
        have hsub : v k - v l = T.points k.succ - T.points l.succ := by
          dsimp [v]
          abel
        rw [hsub]
        exact Submodule.subset_span ⟨k.succ, l.succ, fun h => hkl (Fin.succ_injective _ h), rfl⟩
      have hpol : Matrix.vecMulVec (v k) (v l) + Matrix.vecMulVec (v l) (v k) =
          Matrix.vecMulVec (v k) (v k) + Matrix.vecMulVec (v l) (v l) -
            Matrix.vecMulVec (v k - v l) (v k - v l) := by
        ext r s
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.sub_apply]
        ring
      rw [hpol]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (hdiag k) (hdiag l)) hdiff
