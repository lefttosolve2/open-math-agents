import OMAStatements.S_arxiv_2608_22730

open OMA.S_arxiv_2608_22730

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730.main := by
  intro d hd T A
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro hA
    let symmSub : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
      { carrier := {M | M.IsSymm}
        add_mem' := fun ha hb => Matrix.IsSymm.add ha hb
        zero_mem' := Matrix.isSymm_zero
        smul_mem' := fun c _ ha => Matrix.IsSymm.smul ha c }
    have hle : Submodule.span ℝ (edgeTensors T) ≤ symmSub := by
      refine Submodule.span_le.mpr ?_
      rintro M ⟨i, j, _, rfl⟩
      ext r c
      simp [Matrix.vecMulVec_apply, mul_comm]
    exact hle hA
  · intro hAsymm
    let v : Fin d → (Fin d → ℝ) := fun i => T.points i.succ - T.points 0
    have hli_sub := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
    have hli : LinearIndependent ℝ v := by
      have hinj : Function.Injective
          (fun i : Fin d => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin (d + 1) // x ≠ 0})) :=
        fun a b h => Fin.succ_injective d (congrArg Subtype.val h)
      exact hli_sub.comp (fun i : Fin d => ⟨i.succ, Fin.succ_ne_zero i⟩) hinj
    have hcard : Fintype.card (Fin d) = Module.finrank ℝ (Fin d → ℝ) := by
      simp
    let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) := basisOfLinearIndependentOfCardEqFinrank hli hcard
    have hb_apply : ∀ i : Fin d, b i = v i := fun i => by
      simp [b]
    let P : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' b.equivFun.symm.toLinearMap
    let Q : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' b.equivFun.toLinearMap
    have hPQ : P * Q = 1 := by
      change LinearMap.toMatrix' b.equivFun.symm.toLinearMap *
          LinearMap.toMatrix' b.equivFun.toLinearMap = 1
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : b.equivFun.symm.toLinearMap.comp b.equivFun.toLinearMap = LinearMap.id := by
        ext x i; simp
      rw [hcomp, LinearMap.toMatrix'_id]
    have hP_entry : ∀ r i : Fin d, P r i = v i r := by
      intro r i
      have h1 : b.equivFun.symm (Pi.single i 1) = b i := by
        apply b.equivFun.injective
        rw [LinearEquiv.apply_symm_apply]
        ext j
        simp [Module.Basis.equivFun_apply, Module.Basis.repr_self, Pi.single_apply, eq_comm]
      rw [show P r i = (b.equivFun.symm (Pi.single i 1)) r from rfl, h1, hb_apply]
    let B : Matrix (Fin d) (Fin d) ℝ := Q * A * Q.transpose
    have hBsymm : B.IsSymm := by
      ext i j
      show (Q * A * Q.transpose).transpose i j = (Q * A * Q.transpose) i j
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hAsymm.eq, Matrix.mul_assoc]
    have hA_eq : A = P * B * P.transpose := by
      calc A = 1 * A * 1 := by simp
        _ = (P * Q) * A * (P * Q).transpose := by rw [hPQ, Matrix.transpose_one]
        _ = P * (Q * A * Q.transpose) * P.transpose := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hdiag_mem : ∀ i : Fin d,
        Matrix.vecMulVec (v i) (v i) ∈ Submodule.span ℝ (edgeTensors T) := fun i =>
      Submodule.subset_span ⟨i.succ, 0, Fin.succ_ne_zero i, rfl⟩
    have hpair_mem : ∀ i j : Fin d,
        Matrix.vecMulVec (v i) (v j) + Matrix.vecMulVec (v j) (v i) ∈
          Submodule.span ℝ (edgeTensors T) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact Submodule.add_mem _ (hdiag_mem i) (hdiag_mem i)
      · have hdiff_mem : Matrix.vecMulVec (v i - v j) (v i - v j) ∈
            Submodule.span ℝ (edgeTensors T) := by
          have hvdiff : v i - v j = T.points i.succ - T.points j.succ := by
            ext r; simp only [v, Pi.sub_apply]; ring
          rw [hvdiff]
          exact Submodule.subset_span ⟨i.succ, j.succ, fun h => hij (Fin.succ_injective d h), rfl⟩
        have hexpand : Matrix.vecMulVec (v i) (v j) + Matrix.vecMulVec (v j) (v i) =
            Matrix.vecMulVec (v i) (v i) + Matrix.vecMulVec (v j) (v j) -
              Matrix.vecMulVec (v i - v j) (v i - v j) := by
          ext r c
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.sub_apply]
          ring
        rw [hexpand]
        exact Submodule.sub_mem _ (Submodule.add_mem _ (hdiag_mem i) (hdiag_mem j)) hdiff_mem
    have hA_sum : A = (1 / 2 : ℝ) • ∑ i : Fin d, ∑ j : Fin d,
        B i j • (Matrix.vecMulVec (v i) (v j) + Matrix.vecMulVec (v j) (v i)) := by
      ext r c
      rw [hA_eq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hP_entry, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      have h1 : ∑ x : Fin d, (∑ y : Fin d, v y r * B y x) * v x c =
          ∑ i : Fin d, ∑ j : Fin d, B i j * (v i r * v j c) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ i : Fin d, ∑ j : Fin d, B i j * (v j r * v i c) =
          ∑ i : Fin d, ∑ j : Fin d, B i j * (v i r * v j c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hsym : B j i = B i j := by
          have := congrFun (congrFun hBsymm.eq i) j
          simpa [Matrix.transpose_apply] using this
        rw [hsym]
      have h3 : ∑ i : Fin d, ∑ j : Fin d, B i j * (v i r * v j c + v j r * v i c) =
          (∑ i : Fin d, ∑ j : Fin d, B i j * (v i r * v j c)) +
          (∑ i : Fin d, ∑ j : Fin d, B i j * (v j r * v i c)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [h1, h3, h2]
      ring
    rw [hA_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hpair_mem i j))
