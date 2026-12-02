import OMAStatements.S_mo_324647

-- Problem: Perturbation theory compact operator
-- Upstream: formal-conjectures statements/mo-324647.lean:0 (declaration OMA.S_mo_324647.main)
-- Credit: @sshg-oss (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_324647

open OMA.S_mo_324647
open scoped InnerProductSpace

section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- 连续线性算子的特征空间是闭子空间，因而在完备空间中自身也是完备的。 -/
private lemma eigenspace_isClosed (K : H →L[ℂ] H) (μ : ℂ) :
    IsClosed (Module.End.eigenspace K.toLinearMap μ : Set H) := by
  have hEq : (Module.End.eigenspace K.toLinearMap μ : Set H) =
      {v : H | K v = μ • v} := by
    ext v
    exact Module.End.mem_eigenspace_iff
  rw [hEq]
  exact isClosed_eq K.continuous (continuous_const.smul continuous_id)

/-- 对自伴算子，特征空间正交投影与算子满足 `P_μ (K y) = μ • P_μ y`。 -/
private lemma eigenComponent_map (K : H →L[ℂ] H) (hKs : K.IsSymmetric) (μ : ℂ) (y : H) :
    eigenComponent K μ (K y) = μ • eigenComponent K μ y := by
  have : CompleteSpace (Module.End.eigenspace K.toLinearMap μ) :=
    (eigenspace_isClosed K μ).completeSpace_coe
  unfold eigenComponent
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.smul_mem _ μ (Submodule.starProjection_apply_mem _ y)
  · intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hEig : Module.End.HasEigenvalue K.toLinearMap μ :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨hw, hw0⟩
      have hconj : starRingEnd ℂ μ = μ := hKs.conj_eigenvalue_eq_self hEig
      have hKw : K w = μ • w := Module.End.mem_eigenspace_iff.mp hw
      have hsymm : ⟪K y, w⟫_ℂ = ⟪y, K w⟫_ℂ := hKs y w
      have hproj : ⟪(Module.End.eigenspace K.toLinearMap μ).starProjection y, w⟫_ℂ = ⟪y, w⟫_ℂ := by
        have h0 := Submodule.starProjection_inner_eq_zero (K := Module.End.eigenspace K.toLinearMap μ) y w hw
        rw [inner_sub_left, sub_eq_zero] at h0
        exact h0.symm
      rw [inner_sub_left, inner_smul_left, hconj, hproj, hsymm, hKw, inner_smul_right, sub_self]

/-- 对自伴算子，残差 `K y - z • y` 的特征分量满足 `P_μ (K y - z • y) = (μ - z) • P_μ y`。 -/
private lemma eigenComponent_sub_smul (K : H →L[ℂ] H) (hKs : K.IsSymmetric) (μ z : ℂ) (y : H) :
    eigenComponent K μ (K y - z • y) = (μ - z) • eigenComponent K μ y := by
  have hlin : eigenComponent K μ (K y - z • y) =
      eigenComponent K μ (K y) - z • eigenComponent K μ y := by
    unfold eigenComponent
    rw [map_sub, map_smul]
  rw [hlin, eigenComponent_map K hKs μ y, sub_smul]

/-- 对紧自伴算子，每个向量关于各特征空间正交分量的范数平方和精确等于其范数平方（Parseval 恒等式）。 -/
private lemma hasSum_norm_sq_eigenComponent (K : H →L[ℂ] H)
    (hKc : IsCompactOperator K) (hKs : K.IsSymmetric) (y : H) :
    HasSum (fun μ : ℂ => ‖eigenComponent K μ y‖ ^ 2) (‖y‖ ^ 2) := by
  let E : ℂ → Submodule ℂ H := fun μ => Module.End.eigenspace K.toLinearMap μ
  have : ∀ μ : ℂ, CompleteSpace (E μ) := fun μ => (eigenspace_isClosed K μ).completeSpace_coe
  have hOrtho : OrthogonalFamily ℂ (fun μ => E μ) (fun μ => (E μ).subtypeₗᵢ) :=
    hKs.orthogonalFamily_eigenspaces
  have hBot : (⨆ μ, E μ)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hKc hKs
  have hTop : (⨆ μ, E μ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hBot
  have hHilb : IsHilbertSum ℂ (fun μ => E μ) (fun μ => (E μ).subtypeₗᵢ) :=
    IsHilbertSum.mkInternal E hOrtho hTop.ge
  let Φ : H ≃ₗᵢ[ℂ] lp (fun μ => E μ) 2 := hHilb.linearIsometryEquiv
  -- 证明 Hilbert 直和同构的分量恰好就是各特征空间的正交投影 eigenComponent
  have hComp : ∀ μ : ℂ, ((Φ y μ : E μ) : H) = eigenComponent K μ y := by
    intro μ
    classical
    unfold eigenComponent
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Φ y μ).2
    intro w hw
    let ws : E μ := ⟨w, hw⟩
    have hΦw : Φ w = lp.single 2 μ ws := by
      apply Φ.symm.injective
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact (hHilb.linearIsometryEquiv_symm_apply_single ws).symm
    have hInn : ⟪y, w⟫_ℂ = ⟪((Φ y μ : E μ) : H), w⟫_ℂ := by
      calc
        ⟪y, w⟫_ℂ = ⟪Φ y, Φ w⟫_ℂ := (Φ.inner_map_map y w).symm
        _ = ⟪Φ y, lp.single 2 μ ws⟫_ℂ := by rw [hΦw]
        _ = ⟪Φ y μ, ws⟫_ℂ := lp.inner_single_right μ ws (Φ y)
        _ = ⟪((Φ y μ : E μ) : H), w⟫_ℂ := rfl
    rw [inner_sub_left, hInn, sub_self]
  -- 由 lp 上的内积级数取实部直接得到范数平方和
  have hInnerSum : HasSum (fun μ : ℂ => ⟪Φ y μ, Φ y μ⟫_ℂ) ⟪Φ y, Φ y⟫_ℂ :=
    lp.hasSum_inner (Φ y) (Φ y)
  have hReSum := Complex.reCLM.hasSum hInnerSum
  have hfun : (fun μ : ℂ => Complex.reCLM ⟪Φ y μ, Φ y μ⟫_ℂ) =
      (fun μ : ℂ => ‖eigenComponent K μ y‖ ^ 2) := by
    funext μ
    change RCLike.re ⟪Φ y μ, Φ y μ⟫_ℂ = ‖eigenComponent K μ y‖ ^ 2
    rw [inner_self_eq_norm_sq, ← hComp μ]
    rfl
  have hval : Complex.reCLM ⟪Φ y, Φ y⟫_ℂ = ‖y‖ ^ 2 := by
    change RCLike.re ⟪Φ y, Φ y⟫_ℂ = ‖y‖ ^ 2
    rw [inner_self_eq_norm_sq, Φ.norm_map]
  rwa [hfun, hval] at hReSum

end

theorem proof_main : type_of% @OMA.S_mo_324647.main := by
  intro H _ _ _ K hKc hKs x z ε hx hres
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hres
  -- 第一部分：将 Parseval 恒等式用于残差 K x - z • x，提取远离 z 的特征分量上界
  have hPart1 : ∀ δ : ℝ, 0 < δ →
      (∑' μ : ℂ, if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤
        (ε / δ) ^ 2 := by
    intro δ hδ
    have hResSum : HasSum (fun μ : ℂ => ‖μ - z‖ ^ 2 * ‖eigenComponent K μ x‖ ^ 2)
        (‖K x - z • x‖ ^ 2) := by
      have h := hasSum_norm_sq_eigenComponent K hKc hKs (K x - z • x)
      refine h.congr_fun fun μ => ?_
      rw [eigenComponent_sub_smul K hKs μ z x, norm_smul, mul_pow]
    let g : ℂ → ℝ := fun μ => if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0
    have hg_nonneg : ∀ μ, 0 ≤ δ ^ 2 * g μ := by
      intro μ
      dsimp only [g]
      split_ifs <;> positivity
    have hg_le : ∀ μ, δ ^ 2 * g μ ≤ ‖μ - z‖ ^ 2 * ‖eigenComponent K μ x‖ ^ 2 := by
      intro μ
      dsimp only [g]
      split_ifs with h
      · exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) h) (sq_nonneg _)
      · rw [mul_zero]; positivity
    have hSummable_dg : Summable (fun μ => δ ^ 2 * g μ) :=
      Summable.of_nonneg_of_le hg_nonneg hg_le hResSum.summable
    have hMulLe : δ ^ 2 * ∑' μ : ℂ, g μ ≤ ε ^ 2 := by
      calc
        δ ^ 2 * ∑' μ : ℂ, g μ = ∑' μ : ℂ, δ ^ 2 * g μ := tsum_mul_left.symm
        _ ≤ ∑' μ : ℂ, ‖μ - z‖ ^ 2 * ‖eigenComponent K μ x‖ ^ 2 :=
          hSummable_dg.tsum_le_tsum hg_le hResSum.summable
        _ = ‖K x - z • x‖ ^ 2 := hResSum.tsum_eq
        _ ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (K x - z • x)]) hres
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    rw [div_pow, le_div_iff₀ hδ2]
    linarith
  refine ⟨hPart1, ?_⟩
  -- 第二部分：反证法，若 z 的 δ-邻域内所有特征分量皆为零，则 Parseval 恒等式给出 1 ≤ (ε/δ)^2 < 1
  intro δ hδ
  have hδ0 : 0 < δ := lt_of_le_of_lt hε0 hδ
  have hEx : ∃ μ : ℂ, ‖μ - z‖ < δ ∧ eigenComponent K μ x ≠ 0 := by
    by_contra hNone
    push Not at hNone
    have hParseval := hasSum_norm_sq_eigenComponent K hKc hKs x
    have hEqFun : (fun μ : ℂ => ‖eigenComponent K μ x‖ ^ 2) =
        (fun μ : ℂ => if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) := by
      funext μ
      split_ifs with h
      · rfl
      · have hlt : ‖μ - z‖ < δ := lt_of_not_ge h
        rw [hNone μ hlt, norm_zero, zero_pow two_ne_zero]
    have hOneLe : (1 : ℝ) ≤ (ε / δ) ^ 2 := by
      calc
        (1 : ℝ) = ‖x‖ ^ 2 := by rw [hx, one_pow]
        _ = ∑' μ : ℂ, ‖eigenComponent K μ x‖ ^ 2 := hParseval.tsum_eq.symm
        _ = ∑' μ : ℂ, if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0 := by rw [hEqFun]
        _ ≤ (ε / δ) ^ 2 := hPart1 δ hδ0
    have hFracLt : ε / δ < 1 := (div_lt_one hδ0).mpr hδ
    have hSqLt : (ε / δ) ^ 2 < 1 := by
      nlinarith [div_nonneg hε0 hδ0.le]
    linarith
  obtain ⟨μ, hμ_lt, hv_ne⟩ := hEx
  have : CompleteSpace (Module.End.eigenspace K.toLinearMap μ) :=
    (eigenspace_isClosed K μ).completeSpace_coe
  refine ⟨μ, eigenComponent K μ x, hμ_lt, ?_, ?_⟩
  · exact Module.End.mem_eigenspace_iff.mp
      (Submodule.starProjection_apply_mem (Module.End.eigenspace K.toLinearMap μ) x)
  · have hOrtho : ⟪x - eigenComponent K μ x, eigenComponent K μ x⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero x (eigenComponent K μ x)
        (Submodule.starProjection_apply_mem _ x)
    have hInnEq : ⟪eigenComponent K μ x, x⟫_ℂ = ⟪eigenComponent K μ x, eigenComponent K μ x⟫_ℂ := by
      have h1 : ⟪eigenComponent K μ x, x - eigenComponent K μ x⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hOrtho, map_zero]
      rw [inner_sub_right, sub_eq_zero] at h1
      exact h1
    rw [hInnEq]
    exact inner_self_ne_zero.mpr hv_ne

end OMA.P_mo_324647

theorem OMA.solution : type_of% @OMA.S_mo_324647.main :=
  OMA.P_mo_324647.proof_main
