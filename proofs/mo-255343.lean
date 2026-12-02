import OMAStatements.S_mo_255343

namespace OMA.S_mo_255343_proof

open scoped InnerProductSpace ENNReal NNReal Topology
open Filter

noncomputable section

private abbrev H : Type := lp (fun _ : ℕ => ℂ) 2
private abbrev Hz : Type := lp (fun _ : ℤ => ℂ) 2

private def eN (n : ℕ) : H := lp.single 2 n (1 : ℂ)
private def eZ (n : ℤ) : Hz := lp.single 2 n (1 : ℂ)

private lemma eN_inner_left (n : ℕ) (x : H) : ⟪eN n, x⟫_ℂ = x n := by
  rw [eN, lp.inner_single_left]
  simp [RCLike.inner_apply]

private lemma eN_inner_right (n : ℕ) (x : H) : ⟪x, eN n⟫_ℂ = starRingEnd ℂ (x n) := by
  rw [eN, lp.inner_single_right]
  simp [RCLike.inner_apply]

private lemma eZ_inner_left (n : ℤ) (x : Hz) : ⟪eZ n, x⟫_ℂ = x n := by
  rw [eZ, lp.inner_single_left]
  simp [RCLike.inner_apply]

private lemma eZ_inner_right (n : ℤ) (x : Hz) : ⟪x, eZ n⟫_ℂ = starRingEnd ℂ (x n) := by
  rw [eZ, lp.inner_single_right]
  simp [RCLike.inner_apply]

private lemma hasSum_norm_sq_H (x : H) : HasSum (fun n : ℕ => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [h2, Real.rpow_natCast] using h

private lemma norm_sq_eq_tsum_H (x : H) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 :=
  (hasSum_norm_sq_H x).tsum_eq.symm

private lemma clm_ext_eZ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : Hz →L[ℂ] F} (h : ∀ m : ℤ, f (eZ m) = g (eZ m)) : f = g := by
  refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := 2)) fun m => ?_
  apply ContinuousLinearMap.ext_ring
  simpa [eZ] using h m

private lemma linearIsometry_apply_single_one {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {v : ι → E} (hv : Orthonormal ℂ v) (i : ι) :
    hv.orthogonalFamily.linearIsometry.toContinuousLinearMap (lp.single 2 i (1 : ℂ)) = v i := by
  change hv.orthogonalFamily.linearIsometry (lp.single 2 i (1 : ℂ)) = v i
  rw [OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]

private def shiftEquiv (n : ℤ) : ℤ ≃ ℤ where
  toFun m := m - n
  invFun m := m + n
  left_inv m := sub_add_cancel m n
  right_inv m := add_sub_cancel_right m n

private def revShiftEquiv (m : ℤ) : ℤ ≃ ℤ where
  toFun n := m - n
  invFun n := m - n
  left_inv n := sub_sub_cancel m n
  right_inv n := sub_sub_cancel m n

private lemma sigma_fin_eq {k₁ k₂ : ℕ} {i₁ : Fin (k₁ + 1)} {i₂ : Fin (k₂ + 1)}
    (hk : k₁ = k₂) (hi : i₁.1 = i₂.1) :
    (⟨k₁, i₁⟩ : Σ k : ℕ, Fin (k + 1)) = ⟨k₂, i₂⟩ := by
  subst hk
  congr 1
  exact Fin.ext hi

private def diagEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun q := (q.2.1, q.1 - q.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv q := by
    rcases q with ⟨k, ⟨i, hi⟩⟩
    exact sigma_fin_eq (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)) rfl
  right_inv p := by
    rcases p with ⟨m, n⟩
    exact Prod.ext rfl (Nat.add_sub_cancel_left m n)

private lemma tsum_prod_add_ennreal (g : ℕ → ℝ≥0∞) :
    (∑' m : ℕ, ∑' n : ℕ, g (m + n)) = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * g k := by
  rw [← ENNReal.tsum_prod (f := fun m n => g (m + n))]
  rw [← diagEquiv.tsum_eq]
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  have hterm : (fun i : Fin (k + 1) => g (i.1 + (k - i.1))) = fun _ : Fin (k + 1) => g k := by
    ext i
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)]
  change (∑' i : Fin (k + 1), g (i.1 + (k - i.1))) = ((k + 1 : ℕ) : ℝ≥0∞) * g k
  rw [hterm, tsum_fintype]
  simp [Finset.sum_const]

private lemma re_mul_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : ℂ) (x : E) : (μ * ⟪x, x⟫_ℂ).re = μ.re * ‖x‖ ^ 2 := by
  change RCLike.re (μ * ⟪x, x⟫_ℂ) = RCLike.re μ * ‖x‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal]

private lemma hasSum_of_ennreal_tsum_ofReal {ι : Type*} {f : ι → ℝ} {T : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hT : 0 ≤ T)
    (heq : (∑' i, ENNReal.ofReal (f i)) = ENNReal.ofReal T) :
    HasSum f T := by
  have hne : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤ := by
    rw [heq]
    exact ENNReal.ofReal_ne_top
  have h1 := ENNReal.hasSum_toReal hne
  have h2 : (fun i => (ENNReal.ofReal (f i)).toReal) = f :=
    funext fun i => ENNReal.toReal_ofReal (hf i)
  have h3 : (∑' i, (ENNReal.ofReal (f i)).toReal) = T := by
    rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), heq, ENNReal.toReal_ofReal hT]
  rwa [h3, h2] at h1

private lemma isCompactOperator_of_hs (B : H →L[ℂ] H)
    (hB : Summable (fun n : ℕ => ‖B (eN n)‖ ^ 2)) :
    IsCompactOperator B := by
  let B_N : ℕ → H →L[ℂ] H := fun N =>
    ∑ n ∈ Finset.range N, InnerProductSpace.rankOne ℂ (B (eN n)) (eN n)
  have hrankOne_compact : ∀ n : ℕ,
      IsCompactOperator (InnerProductSpace.rankOne ℂ (B (eN n)) (eN n)) := by
    intro n
    rw [InnerProductSpace.rankOne_def']
    have h1 : IsCompactOperator (innerSL ℂ (eN n)) :=
      isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (eN n))
    exact h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (B (eN n)))
  have hsum_compact : ∀ s : Finset ℕ,
      IsCompactOperator (⇑(∑ n ∈ s, InnerProductSpace.rankOne ℂ (B (eN n)) (eN n))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : ⇑(∑ n ∈ (∅ : Finset ℕ), InnerProductSpace.rankOne ℂ (B (eN n)) (eN n)) =
          (0 : H → H) := by
        funext x
        simp
      rw [h0]
      exact isCompactOperator_zero
    | @insert n s hns ih =>
      have hadd : ⇑(∑ m ∈ insert n s, InnerProductSpace.rankOne ℂ (B (eN m)) (eN m)) =
          ⇑(InnerProductSpace.rankOne ℂ (B (eN n)) (eN n)) +
          ⇑(∑ m ∈ s, InnerProductSpace.rankOne ℂ (B (eN m)) (eN m)) := by
        funext x
        rw [Finset.sum_insert hns]
        rfl
      rw [hadd]
      exact (hrankOne_compact n).add ih
  have hBN_compact : ∀ N : ℕ, IsCompactOperator (B_N N) := fun N => hsum_compact (Finset.range N)
  have hBN_apply : ∀ (N : ℕ) (x : H), B_N N x = ∑ n ∈ Finset.range N, x n • B (eN n) := by
    intro N x
    simp only [B_N, sum_apply, InnerProductSpace.rankOne_apply, eN_inner_left]
  let tailSq : ℕ → ℝ := fun N => ∑' n : ℕ, if N ≤ n then ‖B (eN n)‖ ^ 2 else 0
  have htail_nonneg : ∀ N : ℕ, 0 ≤ tailSq N := fun N =>
    tsum_nonneg fun n => by split_ifs <;> positivity
  have htail_eq : ∀ N : ℕ,
      tailSq N = (∑' n : ℕ, ‖B (eN n)‖ ^ 2) - ∑ n ∈ Finset.range N, ‖B (eN n)‖ ^ 2 := by
    intro N
    have h_fin : HasSum (fun n : ℕ => if n < N then ‖B (eN n)‖ ^ 2 else 0)
        (∑ n ∈ Finset.range N, ‖B (eN n)‖ ^ 2) := by
      have h1 : HasSum (fun n : ℕ => if n < N then ‖B (eN n)‖ ^ 2 else 0)
          (∑ n ∈ Finset.range N, if n < N then ‖B (eN n)‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero fun n hn => by
          rw [Finset.mem_range] at hn
          exact if_neg hn
      have h2 : (∑ n ∈ Finset.range N, if n < N then ‖B (eN n)‖ ^ 2 else 0) =
          ∑ n ∈ Finset.range N, ‖B (eN n)‖ ^ 2 :=
        Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
      rwa [h2] at h1
    have h_sub := hB.hasSum.sub h_fin
    have h_fun : (fun n : ℕ => ‖B (eN n)‖ ^ 2 - if n < N then ‖B (eN n)‖ ^ 2 else 0) =
        fun n : ℕ => if N ≤ n then ‖B (eN n)‖ ^ 2 else 0 := by
      ext n
      by_cases hn : n < N
      · simp [hn, not_le.mpr hn]
      · simp [hn, le_of_not_gt hn]
    rw [h_fun] at h_sub
    exact h_sub.tsum_eq
  have hbound : ∀ N : ℕ, ‖B - B_N N‖ ≤ √(tailSq N) := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound (B - B_N N) (Real.sqrt_nonneg (tailSq N)) fun x => ?_
    have hx_sum : HasSum (fun n : ℕ => x n • eN n) x := by
      refine (lp.hasSum_single (ENNReal.ofNat_ne_top (n := 2)) x).congr_fun fun n => ?_
      rw [eN, ← lp.single_smul, smul_eq_mul, mul_one]
    have hBx : HasSum (fun n : ℕ => x n • B (eN n)) (B x) := by
      refine (hx_sum.mapL B).congr_fun fun n => ?_
      rw [map_smul]
    have hBNx : HasSum (fun n : ℕ => if n < N then x n • B (eN n) else 0) (B_N N x) := by
      have h1 : HasSum (fun n : ℕ => if n < N then x n • B (eN n) else 0)
          (∑ n ∈ Finset.range N, if n < N then x n • B (eN n) else 0) :=
        hasSum_sum_of_ne_finset_zero fun n hn => by
          rw [Finset.mem_range] at hn
          exact if_neg hn
      have h2 : (∑ n ∈ Finset.range N, if n < N then x n • B (eN n) else 0) = B_N N x := by
        rw [hBN_apply]
        exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
      rwa [h2] at h1
    have hDiff : HasSum (fun n : ℕ => if N ≤ n then x n • B (eN n) else 0) ((B - B_N N) x) := by
      refine (hBx.sub hBNx).congr_fun fun n => ?_
      by_cases hn : n < N
      · simp [hn, not_le.mpr hn]
      · simp [hn, le_of_not_gt hn]
    let g : ℕ → ℝ := fun n => if N ≤ n then ‖B (eN n)‖ else 0
    have hg_sq : ∀ n : ℕ, ‖g n‖ ^ 2 = if N ≤ n then ‖B (eN n)‖ ^ 2 else 0 := fun n => by
      dsimp [g]
      split_ifs
      · exact sq_abs _
      · simp
    have hg_summ : Summable (fun n : ℕ => ‖g n‖ ^ 2) := by
      refine hB.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
      rw [hg_sq]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    have hg_mem : Memℓp g 2 := by
      refine memℓp_gen ?_
      have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      simpa only [h2, Real.rpow_natCast] using hg_summ
    let bTail : lp (fun _ : ℕ => ℝ) 2 := ⟨g, hg_mem⟩
    have hbTail_norm : ‖bTail‖ = √(tailSq N) := by
      rw [← Real.sqrt_sq (norm_nonneg bTail)]
      congr 1
      have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) bTail
      simp only [h2, Real.rpow_natCast] at h
      rw [h]
      exact tsum_congr hg_sq
    have hHolder : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
      rw [Real.holderConjugate_iff]
      norm_num
    have hCS := lp.tsum_mul_le_mul_norm hHolder (lp.toNorm x) bTail
    have hnorm_eq : ∀ n : ℕ,
        ‖if N ≤ n then x n • B (eN n) else 0‖ = ‖(lp.toNorm x) n‖ * ‖bTail n‖ := by
      intro n
      change ‖if N ≤ n then x n • B (eN n) else 0‖ = ‖‖x n‖‖ * ‖g n‖
      by_cases hn : N ≤ n
      · simp only [g, if_pos hn, norm_smul, norm_norm]
      · simp only [g, if_neg hn, norm_zero, mul_zero]
    calc ‖(B - B_N N) x‖
        ≤ ∑' n : ℕ, ‖(lp.toNorm x) n‖ * ‖bTail n‖ :=
          hDiff.norm_le_of_bounded hCS.1.hasSum fun n => le_of_eq (hnorm_eq n)
      _ ≤ ‖lp.toNorm x‖ * ‖bTail‖ := hCS.2
      _ = √(tailSq N) * ‖x‖ := by rw [lp.norm_toNorm, hbTail_norm, mul_comm]
  have hTendsto : Tendsto B_N atTop (𝓝 B) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_sum_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ‖B (eN n)‖ ^ 2) atTop
        (𝓝 (∑' n : ℕ, ‖B (eN n)‖ ^ 2)) := hB.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at h_sum_lim
    obtain ⟨N₀, hN₀⟩ := h_sum_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN
    rw [Real.dist_eq, abs_lt] at h1
    have htail_lt : tailSq N < ε ^ 2 := by
      rw [htail_eq N]
      linarith
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖B - B_N N‖
        ≤ √(tailSq N) := hbound N
      _ < √(ε ^ 2) := Real.sqrt_lt_sqrt (htail_nonneg N) htail_lt
      _ = ε := Real.sqrt_sq hε.le
  exact isCompactOperator_of_tendsto hTendsto (Eventually.of_forall hBN_compact)

private theorem hasSum_eigenvalues_of_hs (B : H →L[ℂ] H)
    (hB : Summable (fun n : ℕ => ‖B (eN n)‖ ^ 2)) :
    HasSum
      (fun μ : ℂ => μ.re * (Module.finrank ℂ (Module.End.eigenspace
        ((ContinuousLinearMap.adjoint B ∘L B : H →L[ℂ] H) : Module.End ℂ H) μ) : ℝ))
      (∑' n : ℕ, ‖B (eN n)‖ ^ 2) := by
  classical
  let K : H →L[ℂ] H := ContinuousLinearMap.adjoint B ∘L B
  have hK_compact : IsCompactOperator K :=
    (isCompactOperator_of_hs B hB).clm_comp (ContinuousLinearMap.adjoint B)
  have hK_symm : (K : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    change ⟪ContinuousLinearMap.adjoint B (B x), y⟫_ℂ =
      ⟪x, ContinuousLinearMap.adjoint B (B y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  let Eμ : ℂ → Submodule ℂ H := fun μ => Module.End.eigenspace (K : Module.End ℂ H) μ
  haveI hE_complete : ∀ μ : ℂ, CompleteSpace (Eμ μ) := fun μ =>
    (ContinuousLinearMap.isClosed_eigenspace K μ).completeSpace_coe
  have hK_ortho : OrthogonalFamily ℂ (fun μ : ℂ => Eμ μ) (fun μ => (Eμ μ).subtypeₗᵢ) :=
    hK_symm.orthogonalFamily_eigenspaces
  have hK_bot : (⨆ μ : ℂ, Eμ μ)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK_compact hK_symm
  have hK_total : ⊤ ≤ (⨆ μ : ℂ, Eμ μ).topologicalClosure :=
    le_of_eq (Submodule.topologicalClosure_eq_top_iff.mpr hK_bot).symm
  have hK_hilb : IsHilbertSum ℂ (fun μ : ℂ => Eμ μ) (fun μ => (Eμ μ).subtypeₗᵢ) :=
    IsHilbertSum.mkInternal Eμ hK_ortho hK_total
  let Φ : H ≃ₗᵢ[ℂ] lp (fun μ : ℂ => Eμ μ) 2 := hK_hilb.linearIsometryEquiv
  have hΦ_proj : ∀ (x : H) (μ : ℂ), Φ x μ = (Eμ μ).orthogonalProjectionOnto x := by
    intro x μ
    apply Subtype.ext
    change ((Φ x μ : Eμ μ) : H) = (Eμ μ).starProjection x
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Φ x μ).2 fun w hw => ?_).symm
    rw [inner_sub_left, sub_eq_zero]
    let w' : Eμ μ := ⟨w, hw⟩
    have hΦw : Φ w = lp.single 2 μ w' := by
      have hsym : Φ.symm (lp.single 2 μ w') = w := by
        simpa [Φ, w'] using hK_hilb.linearIsometryEquiv_symm_apply_single (i := μ) w'
      rw [← hsym, LinearIsometryEquiv.apply_symm_apply]
    calc ⟪x, w⟫_ℂ
        = ⟪Φ x, Φ w⟫_ℂ := (Φ.inner_map_map x w).symm
      _ = ⟪Φ x, lp.single 2 μ w'⟫_ℂ := by rw [hΦw]
      _ = ⟪Φ x μ, w'⟫_ℂ := lp.inner_single_right μ w' (Φ x)
      _ = ⟪((Φ x μ : Eμ μ) : H), w⟫_ℂ := rfl
  have heig_re_nonneg : ∀ μ : ℂ, Eμ μ ≠ ⊥ → 0 ≤ μ.re := by
    intro μ hμ
    rw [Submodule.ne_bot_iff] at hμ
    obtain ⟨v, hv, hv0⟩ := hμ
    have hKv : K v = μ • v := Module.End.mem_eigenspace_iff.mp hv
    have hnorm : ‖B v‖ ^ 2 = (⟪v, K v⟫_ℂ).re :=
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right B v
    have hre : (⟪v, K v⟫_ℂ).re = μ.re * ‖v‖ ^ 2 := by
      rw [hKv, inner_smul_right, re_mul_inner_self]
    have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have hnn : 0 ≤ μ.re * ‖v‖ ^ 2 := by
      rw [← hre, ← hnorm]
      exact sq_nonneg _
    exact nonneg_of_mul_nonneg_left hnn hpos
  have hB_norm_sq : ∀ x : H, HasSum (fun μ : ℂ => μ.re * ‖Φ x μ‖ ^ 2) (‖B x‖ ^ 2) := by
    intro x
    have hx_sum : HasSum (fun μ : ℂ => ((Φ x μ : Eμ μ) : H)) x := by
      simpa [Φ] using hK_hilb.hasSum_linearIsometryEquiv_symm (Φ x)
    have hKx_sum : HasSum (fun μ : ℂ => K ((Φ x μ : Eμ μ) : H)) (K x) := hx_sum.mapL K
    have hinner_sum : HasSum (fun μ : ℂ => ⟪x, K ((Φ x μ : Eμ μ) : H)⟫_ℂ) ⟪x, K x⟫_ℂ :=
      hKx_sum.mapL (innerSL ℂ x)
    have hre_sum : HasSum (fun μ : ℂ => Complex.reCLM ⟪x, K ((Φ x μ : Eμ μ) : H)⟫_ℂ)
        (Complex.reCLM ⟪x, K x⟫_ℂ) := hinner_sum.mapL Complex.reCLM
    have hrhs : Complex.reCLM ⟪x, K x⟫_ℂ = ‖B x‖ ^ 2 :=
      (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right B x).symm
    rw [hrhs] at hre_sum
    refine hre_sum.congr_fun fun μ => ?_
    have hKμ : K ((Φ x μ : Eμ μ) : H) = μ • ((Φ x μ : Eμ μ) : H) :=
      Module.End.mem_eigenspace_iff.mp (Φ x μ).2
    have hproj_inner : ⟪x, ((Φ x μ : Eμ μ) : H)⟫_ℂ = ⟪Φ x μ, Φ x μ⟫_ℂ := by
      have h := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
        ((Eμ μ).orthogonalProjectionOnto x) x
      rw [hΦ_proj x μ]
      exact h.symm
    rw [Complex.reCLM_apply, hKμ, inner_smul_right, hproj_inner, re_mul_inner_self]
  have hterm_nonneg : ∀ (x : H) (μ : ℂ), 0 ≤ μ.re * ‖Φ x μ‖ ^ 2 := by
    intro x μ
    by_cases hbot : Eμ μ = ⊥
    · have h0 : Φ x μ = 0 := Subtype.ext <|
        (Submodule.mem_bot ℂ).mp ((SetLike.ext_iff.mp hbot ((Φ x μ : Eμ μ) : H)).mp (Φ x μ).2)
      simp [h0]
    · exact mul_nonneg (heig_re_nonneg μ hbot) (sq_nonneg _)
  have hdim : ∀ μ : ℂ, μ ≠ 0 →
      (∑' n : ℕ, ENNReal.ofReal (‖Φ (eN n) μ‖ ^ 2)) =
        ENNReal.ofReal (Module.finrank ℂ (Eμ μ) : ℝ) := by
    intro μ hμ
    haveI hfin : FiniteDimensional ℂ (Eμ μ) :=
      ContinuousLinearMap.finite_dimensional_eigenspace hK_compact μ hμ
    let b : OrthonormalBasis (Fin (Module.finrank ℂ (Eμ μ))) ℂ (Eμ μ) :=
      stdOrthonormalBasis ℂ (Eμ μ)
    have hparseval : ∀ n : ℕ,
        ‖Φ (eN n) μ‖ ^ 2 = ∑ i : Fin (Module.finrank ℂ (Eμ μ)), ‖((b i : Eμ μ) : H) n‖ ^ 2 := by
      intro n
      rw [← b.sum_sq_norm_inner_right (Φ (eN n) μ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΦ_proj (eN n) μ, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (eN n),
        eN_inner_right n ((b i : Eμ μ) : H), starRingEnd_apply, norm_star]
    calc (∑' n : ℕ, ENNReal.ofReal (‖Φ (eN n) μ‖ ^ 2))
        = ∑' n : ℕ, ENNReal.ofReal
            (∑ i : Fin (Module.finrank ℂ (Eμ μ)), ‖((b i : Eμ μ) : H) n‖ ^ 2) :=
          tsum_congr fun n => by rw [hparseval n]
      _ = ∑' n : ℕ, ∑ i : Fin (Module.finrank ℂ (Eμ μ)),
            ENNReal.ofReal (‖((b i : Eμ μ) : H) n‖ ^ 2) :=
          tsum_congr fun n => ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)
      _ = ∑' n : ℕ, ∑' i : Fin (Module.finrank ℂ (Eμ μ)),
            ENNReal.ofReal (‖((b i : Eμ μ) : H) n‖ ^ 2) :=
          tsum_congr fun n => (tsum_fintype _).symm
      _ = ∑' i : Fin (Module.finrank ℂ (Eμ μ)), ∑' n : ℕ,
            ENNReal.ofReal (‖((b i : Eμ μ) : H) n‖ ^ 2) := ENNReal.tsum_comm
      _ = ∑ i : Fin (Module.finrank ℂ (Eμ μ)), ∑' n : ℕ,
            ENNReal.ofReal (‖((b i : Eμ μ) : H) n‖ ^ 2) := tsum_fintype _
      _ = ∑ i : Fin (Module.finrank ℂ (Eμ μ)), ENNReal.ofReal (‖((b i : Eμ μ) : H)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hasSum_norm_sq_H _).summable,
            norm_sq_eq_tsum_H]
      _ = ∑ _i : Fin (Module.finrank ℂ (Eμ μ)), ENNReal.ofReal 1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnorm : ‖((b i : Eμ μ) : H)‖ = 1 := by
            rw [Submodule.norm_coe]
            exact b.norm_eq_one i
          rw [hnorm, one_pow]
      _ = ENNReal.ofReal (Module.finrank ℂ (Eμ μ) : ℝ) := by
          simp [Finset.sum_const, ENNReal.ofReal_natCast]
  have hbot_finrank : Module.finrank ℂ (⊥ : Submodule ℂ H) = 0 :=
    Module.finrank_eq_of_rank_eq (rank_bot ℂ H)
  have hennreal_eq :
      (∑' μ : ℂ, ENNReal.ofReal (μ.re * (Module.finrank ℂ (Eμ μ) : ℝ))) =
        ENNReal.ofReal (∑' n : ℕ, ‖B (eN n)‖ ^ 2) := by
    calc (∑' μ : ℂ, ENNReal.ofReal (μ.re * (Module.finrank ℂ (Eμ μ) : ℝ)))
        = ∑' μ : ℂ, ENNReal.ofReal μ.re * (∑' n : ℕ, ENNReal.ofReal (‖Φ (eN n) μ‖ ^ 2)) := by
          refine tsum_congr fun μ => ?_
          by_cases hμ : μ = 0
          · subst hμ
            simp
          · rw [hdim μ hμ]
            by_cases hbot : Eμ μ = ⊥
            · rw [hbot, hbot_finrank]
              simp
            · rw [ENNReal.ofReal_mul (heig_re_nonneg μ hbot)]
      _ = ∑' μ : ℂ, ∑' n : ℕ, ENNReal.ofReal (μ.re * ‖Φ (eN n) μ‖ ^ 2) := by
          refine tsum_congr fun μ => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n => ?_
          by_cases hbot : Eμ μ = ⊥
          · have h0 : Φ (eN n) μ = 0 := Subtype.ext <|
              (Submodule.mem_bot ℂ).mp
                ((SetLike.ext_iff.mp hbot ((Φ (eN n) μ : Eμ μ) : H)).mp (Φ (eN n) μ).2)
            simp [h0]
          · rw [ENNReal.ofReal_mul (heig_re_nonneg μ hbot)]
      _ = ∑' n : ℕ, ∑' μ : ℂ, ENNReal.ofReal (μ.re * ‖Φ (eN n) μ‖ ^ 2) := ENNReal.tsum_comm
      _ = ∑' n : ℕ, ENNReal.ofReal (‖B (eN n)‖ ^ 2) := by
          refine tsum_congr fun n => ?_
          have hsum := hB_norm_sq (eN n)
          rw [← ENNReal.ofReal_tsum_of_nonneg (hterm_nonneg (eN n)) hsum.summable, hsum.tsum_eq]
      _ = ENNReal.ofReal (∑' n : ℕ, ‖B (eN n)‖ ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hB).symm
  refine hasSum_of_ennreal_tsum_ofReal (fun μ => ?_) (tsum_nonneg fun _ => sq_nonneg _) hennreal_eq
  change 0 ≤ μ.re * (Module.finrank ℂ (Eμ μ) : ℝ)
  by_cases hbot : Eμ μ = ⊥
  · rw [hbot, hbot_finrank]
    simp
  · exact mul_nonneg (heig_re_nonneg μ hbot) (Nat.cast_nonneg _)

private def eigenspaceEquiv (A : H →L[ℂ] H) {μ : ℂ} (hμ : μ ≠ 1) :
    Module.End.eigenspace
      (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
        Module.End ℂ H)) μ ≃ₗ[ℂ]
    Module.End.eigenspace
      (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
        Module.End ℂ H)) μ :=
  let h1μ : (1 - μ : ℂ) ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hA_mul : ∀ v : H,
      v ∈ Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
          Module.End ℂ H)) μ →
      ContinuousLinearMap.adjoint A (A v) = (1 - μ) • v := fun v hv => by
    have hv1 : v - ContinuousLinearMap.adjoint A (A v) = μ • v :=
      Module.End.mem_eigenspace_iff.mp hv
    rw [sub_smul, one_smul, ← hv1, sub_sub_cancel]
  have hAadj_mul : ∀ w : H,
      w ∈ Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
          Module.End ℂ H)) μ →
      A (ContinuousLinearMap.adjoint A w) = (1 - μ) • w := fun w hw => by
    have hw1 : w - A (ContinuousLinearMap.adjoint A w) = μ • w :=
      Module.End.mem_eigenspace_iff.mp hw
    rw [sub_smul, one_smul, ← hw1, sub_sub_cancel]
  have hmap : ∀ v : H,
      v ∈ Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
          Module.End ℂ H)) μ →
      A v ∈ Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
          Module.End ℂ H)) μ := fun v hv => by
    rw [Module.End.mem_eigenspace_iff]
    change A v - A (ContinuousLinearMap.adjoint A (A v)) = μ • A v
    rw [hA_mul v hv, map_smul, sub_smul, one_smul, sub_sub_cancel]
  have hinv : ∀ w : H,
      w ∈ Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
          Module.End ℂ H)) μ →
      (1 - μ)⁻¹ • ContinuousLinearMap.adjoint A w ∈ Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
          Module.End ℂ H)) μ := fun w hw => by
    refine Submodule.smul_mem _ (1 - μ)⁻¹ ?_
    rw [Module.End.mem_eigenspace_iff]
    change ContinuousLinearMap.adjoint A w -
      ContinuousLinearMap.adjoint A (A (ContinuousLinearMap.adjoint A w)) =
      μ • ContinuousLinearMap.adjoint A w
    rw [hAadj_mul w hw, map_smul, sub_smul, one_smul, sub_sub_cancel]
  { toFun := fun x => ⟨A x.1, hmap x.1 x.2⟩
    map_add' := fun x y => Subtype.ext (map_add A x.1 y.1)
    map_smul' := fun c x => Subtype.ext (map_smul A c x.1)
    invFun := fun y => ⟨(1 - μ)⁻¹ • ContinuousLinearMap.adjoint A y.1, hinv y.1 y.2⟩
    left_inv := fun x => by
      apply Subtype.ext
      change (1 - μ)⁻¹ • ContinuousLinearMap.adjoint A (A x.1) = x.1
      rw [hA_mul x.1 x.2, smul_smul, inv_mul_cancel₀ h1μ, one_smul]
    right_inv := fun y => by
      apply Subtype.ext
      change A ((1 - μ)⁻¹ • ContinuousLinearMap.adjoint A y.1) = y.1
      rw [map_smul, hAadj_mul y.1 y.2, smul_smul, inv_mul_cancel₀ h1μ, one_smul] }

private lemma orthonormal_eZ_nat : Orthonormal ℂ (fun n : ℕ => eZ (n : ℤ)) := by
  rw [orthonormal_iff_ite]
  intro n₁ n₂
  rw [eZ_inner_left, eZ, lp.single_apply, Pi.single_apply]
  simp [Int.ofNat_inj]

private lemma orthonormal_eZ_neg : Orthonormal ℂ (fun n : ℕ => eZ (-((n : ℤ) + 1))) := by
  rw [orthonormal_iff_ite]
  intro n₁ n₂
  rw [eZ_inner_left, eZ, lp.single_apply, Pi.single_apply]
  have hiff : (-((n₁ : ℤ) + 1) = -((n₂ : ℤ) + 1)) ↔ n₁ = n₂ := by omega
  simp [hiff]

private def iPosLI : H →ₗᵢ[ℂ] Hz := orthonormal_eZ_nat.orthogonalFamily.linearIsometry
private def iNegLI : H →ₗᵢ[ℂ] Hz := orthonormal_eZ_neg.orthogonalFamily.linearIsometry
private def iPos : H →L[ℂ] Hz := iPosLI.toContinuousLinearMap
private def iNeg : H →L[ℂ] Hz := iNegLI.toContinuousLinearMap

private lemma iPos_eN (n : ℕ) : iPos (eN n) = eZ (n : ℤ) :=
  linearIsometry_apply_single_one orthonormal_eZ_nat n

private lemma iNeg_eN (n : ℕ) : iNeg (eN n) = eZ (-((n : ℤ) + 1)) :=
  linearIsometry_apply_single_one orthonormal_eZ_neg n

private lemma adjoint_iPos_comp_iPos :
    ContinuousLinearMap.adjoint iPos ∘L iPos = ContinuousLinearMap.id ℂ H := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.id_apply]
  exact iPosLI.inner_map_map x y

private lemma iPos_proj_add_iNeg_proj :
    iPos ∘L ContinuousLinearMap.adjoint iPos + iNeg ∘L ContinuousLinearMap.adjoint iNeg =
      ContinuousLinearMap.id ℂ Hz := by
  refine clm_ext_eZ fun m => ?_
  cases m with
  | ofNat n =>
    have h1 : ContinuousLinearMap.adjoint iPos (eZ (n : ℤ)) = eN n := by
      ext k
      rw [← eN_inner_left, ContinuousLinearMap.adjoint_inner_right, iPos_eN,
        eZ_inner_left, eZ, eN, lp.single_apply, lp.single_apply, Pi.single_apply,
        Pi.single_apply]
      simp [Int.ofNat_inj]
    have h2 : ContinuousLinearMap.adjoint iNeg (eZ (n : ℤ)) = 0 := by
      ext k
      rw [← eN_inner_left, ContinuousLinearMap.adjoint_inner_right, iNeg_eN,
        eZ_inner_left, eZ, lp.single_apply, Pi.single_apply]
      have hne : -((k : ℤ) + 1) ≠ (n : ℤ) := by omega
      rw [if_neg hne]
      rfl
    change iPos (ContinuousLinearMap.adjoint iPos (eZ (n : ℤ))) +
      iNeg (ContinuousLinearMap.adjoint iNeg (eZ (n : ℤ))) = eZ (n : ℤ)
    rw [h1, h2, iPos_eN, map_zero, add_zero]
  | negSucc n =>
    have hm : Int.negSucc n = -((n : ℤ) + 1) := by omega
    rw [hm]
    have h1 : ContinuousLinearMap.adjoint iPos (eZ (-((n : ℤ) + 1))) = 0 := by
      ext k
      rw [← eN_inner_left, ContinuousLinearMap.adjoint_inner_right, iPos_eN,
        eZ_inner_left, eZ, lp.single_apply, Pi.single_apply]
      have hne : (k : ℤ) ≠ -((n : ℤ) + 1) := by omega
      rw [if_neg hne]
      rfl
    have h2 : ContinuousLinearMap.adjoint iNeg (eZ (-((n : ℤ) + 1))) = eN n := by
      ext k
      rw [← eN_inner_left, ContinuousLinearMap.adjoint_inner_right, iNeg_eN,
        eZ_inner_left, eZ, eN, lp.single_apply, lp.single_apply, Pi.single_apply,
        Pi.single_apply]
      have hiff : (-((k : ℤ) + 1) = -((n : ℤ) + 1)) ↔ k = n := by omega
      simp [hiff]
    change iPos (ContinuousLinearMap.adjoint iPos (eZ (-((n : ℤ) + 1)))) +
      iNeg (ContinuousLinearMap.adjoint iNeg (eZ (-((n : ℤ) + 1)))) = eZ (-((n : ℤ) + 1))
    rw [h1, h2, iNeg_eN, map_zero, zero_add]

private lemma ha_norm_sq_hasSum (a : ℤ → ℂ)
    (ha_orth : ∀ k : ℤ,
      HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0)) :
    HasSum (fun n : ℤ => ‖a n‖ ^ 2) 1 := by
  have h0 : HasSum (fun n : ℤ => a n * starRingEnd ℂ (a n)) 1 := by
    simpa using ha_orth 0
  have hre : HasSum (fun n : ℤ => Complex.reCLM (a n * starRingEnd ℂ (a n)))
      (Complex.reCLM 1) := h0.mapL Complex.reCLM
  rw [Complex.reCLM_apply, Complex.one_re] at hre
  refine hre.congr_fun fun n => ?_
  have h1 : ‖a n‖ ^ 2 = RCLike.re (inner ℂ (a n) (a n)) := norm_sq_eq_re_inner (𝕜 := ℂ) (a n)
  rw [RCLike.inner_apply] at h1
  exact h1

private def shiftVec (a : ℤ → ℂ) (ha_sq : Summable (fun n : ℤ => ‖a n‖ ^ 2)) (n : ℤ) : Hz :=
  ⟨fun m : ℤ => a (m - n), by
    refine memℓp_gen ?_
    have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simp_rw [h2, Real.rpow_natCast]
    exact (shiftEquiv n).summable_iff.mpr ha_sq⟩

private lemma orthonormal_shiftVec (a : ℤ → ℂ)
    (ha_orth : ∀ k : ℤ,
      HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0)) :
    Orthonormal ℂ (shiftVec a (ha_norm_sq_hasSum a ha_orth).summable) := by
  rw [orthonormal_iff_ite]
  intro n₁ n₂
  let u := shiftVec a (ha_norm_sq_hasSum a ha_orth).summable
  calc ⟪u n₁, u n₂⟫_ℂ
      = ∑' m : ℤ, ⟪u n₁ m, u n₂ m⟫_ℂ := lp.inner_eq_tsum (u n₁) (u n₂)
    _ = ∑' m : ℤ, a (m - n₂) * starRingEnd ℂ (a (m - n₁)) :=
        tsum_congr fun m => RCLike.inner_apply (u n₁ m) (u n₂ m)
    _ = ∑' r : ℤ, a (((shiftEquiv n₂).symm r) - n₂) *
          starRingEnd ℂ (a (((shiftEquiv n₂).symm r) - n₁)) :=
        ((shiftEquiv n₂).symm.tsum_eq _).symm
    _ = ∑' r : ℤ, a r * starRingEnd ℂ (a (r + (n₂ - n₁))) := by
        refine tsum_congr fun r => ?_
        dsimp [shiftEquiv]
        have h1 : r + n₂ - n₂ = r := by ring
        have h2 : r + n₂ - n₁ = r + (n₂ - n₁) := by ring
        rw [h1, h2]
    _ = if n₂ - n₁ = 0 then 1 else 0 := (ha_orth (n₂ - n₁)).tsum_eq
    _ = if n₁ = n₂ then 1 else 0 := by
        by_cases h : n₁ = n₂
        · simp [h]
        · have hne : n₂ - n₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
          simp [h, hne]

private def convLI (a : ℤ → ℂ)
    (ha_orth : ∀ k : ℤ,
      HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0)) :
    Hz →ₗᵢ[ℂ] Hz :=
  (orthonormal_shiftVec a ha_orth).orthogonalFamily.linearIsometry

private def convOp (a : ℤ → ℂ)
    (ha_orth : ∀ k : ℤ,
      HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0)) :
    Hz →L[ℂ] Hz :=
  (convLI a ha_orth).toContinuousLinearMap

private lemma convOp_eZ (a : ℤ → ℂ)
    (ha_orth : ∀ k : ℤ,
      HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0)) (n : ℤ) :
    convOp a ha_orth (eZ n) = shiftVec a (ha_norm_sq_hasSum a ha_orth).summable n :=
  linearIsometry_apply_single_one (orthonormal_shiftVec a ha_orth) n

private lemma adjoint_convOp_comp_convOp (a : ℤ → ℂ)
    (ha_orth : ∀ k : ℤ,
      HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0)) :
    ContinuousLinearMap.adjoint (convOp a ha_orth) ∘L convOp a ha_orth =
      ContinuousLinearMap.id ℂ Hz := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.id_apply]
  exact (convLI a ha_orth).inner_map_map x y

private lemma adjoint_convOp_eZ_apply (a : ℤ → ℂ)
    (ha_orth : ∀ k : ℤ,
      HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0))
    (m n : ℤ) :
    (ContinuousLinearMap.adjoint (convOp a ha_orth) (eZ m)) n = starRingEnd ℂ (a (m - n)) := by
  calc (ContinuousLinearMap.adjoint (convOp a ha_orth) (eZ m)) n
      = ⟪eZ n, ContinuousLinearMap.adjoint (convOp a ha_orth) (eZ m)⟫_ℂ := (eZ_inner_left n _).symm
    _ = ⟪convOp a ha_orth (eZ n), eZ m⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right (convOp a ha_orth) (eZ n) (eZ m)
    _ = ⟪shiftVec a (ha_norm_sq_hasSum a ha_orth).summable n, eZ m⟫_ℂ := by rw [convOp_eZ]
    _ = starRingEnd ℂ (shiftVec a (ha_norm_sq_hasSum a ha_orth).summable n m) := eZ_inner_right m _
    _ = starRingEnd ℂ (a (m - n)) := rfl

private lemma convOp_comp_adjoint_convOp (a : ℤ → ℂ)
    (ha_orth : ∀ k : ℤ,
      HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0)) :
    convOp a ha_orth ∘L ContinuousLinearMap.adjoint (convOp a ha_orth) =
      ContinuousLinearMap.id ℂ Hz := by
  let U := convOp a ha_orth
  refine clm_ext_eZ fun m₂ => ?_
  ext m₁
  calc ((U ∘L ContinuousLinearMap.adjoint U) (eZ m₂)) m₁
      = ⟪eZ m₁, U (ContinuousLinearMap.adjoint U (eZ m₂))⟫_ℂ := (eZ_inner_left m₁ _).symm
    _ = ⟪ContinuousLinearMap.adjoint U (eZ m₁), ContinuousLinearMap.adjoint U (eZ m₂)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left U _ _).symm
    _ = ∑' n : ℤ, ⟪(ContinuousLinearMap.adjoint U (eZ m₁)) n,
          (ContinuousLinearMap.adjoint U (eZ m₂)) n⟫_ℂ := lp.inner_eq_tsum _ _
    _ = ∑' n : ℤ, a (m₁ - n) * starRingEnd ℂ (a (m₂ - n)) := by
        refine tsum_congr fun n => ?_
        dsimp only [U]
        rw [adjoint_convOp_eZ_apply a ha_orth m₁ n, adjoint_convOp_eZ_apply a ha_orth m₂ n,
          RCLike.inner_apply, starRingEnd_self_apply, mul_comm]
    _ = ∑' r : ℤ, a (m₁ - (revShiftEquiv m₁ r)) *
          starRingEnd ℂ (a (m₂ - (revShiftEquiv m₁ r))) := ((revShiftEquiv m₁).tsum_eq _).symm
    _ = ∑' r : ℤ, a r * starRingEnd ℂ (a (r + (m₂ - m₁))) := by
        refine tsum_congr fun r => ?_
        dsimp [revShiftEquiv]
        have h1 : m₁ - (m₁ - r) = r := by ring
        have h2 : m₂ - (m₁ - r) = r + (m₂ - m₁) := by ring
        rw [h1, h2]
    _ = if m₂ - m₁ = 0 then 1 else 0 := (ha_orth (m₂ - m₁)).tsum_eq
    _ = (eZ m₂) m₁ := by
        rw [eZ, lp.single_apply, Pi.single_apply]
        by_cases h : m₁ = m₂
        · simp [h]
        · have hne : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
          simp [h, hne]

private lemma hankel₁_identity {U : Hz →L[ℂ] Hz}
    (hU_left : ContinuousLinearMap.adjoint U ∘L U = ContinuousLinearMap.id ℂ Hz) :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iNeg ∘L U ∘L iPos) ∘L
      (ContinuousLinearMap.adjoint iNeg ∘L U ∘L iPos) =
    ContinuousLinearMap.id ℂ H -
      ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) ∘L
        (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) := by
  have hsum :
      ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) ∘L
        (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) +
      ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iNeg ∘L U ∘L iPos) ∘L
        (ContinuousLinearMap.adjoint iNeg ∘L U ∘L iPos) =
      ContinuousLinearMap.id ℂ H := by
    calc ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) ∘L
          (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) +
        ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iNeg ∘L U ∘L iPos) ∘L
          (ContinuousLinearMap.adjoint iNeg ∘L U ∘L iPos)
        = ContinuousLinearMap.adjoint iPos ∘L ContinuousLinearMap.adjoint U ∘L
            (iPos ∘L ContinuousLinearMap.adjoint iPos +
              iNeg ∘L ContinuousLinearMap.adjoint iNeg) ∘L U ∘L iPos := by
          simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
            ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
            ContinuousLinearMap.comp_assoc]
      _ = ContinuousLinearMap.adjoint iPos ∘L (ContinuousLinearMap.adjoint U ∘L U) ∘L iPos := by
          rw [iPos_proj_add_iNeg_proj, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
      _ = ContinuousLinearMap.id ℂ H := by
          rw [hU_left, ContinuousLinearMap.id_comp, adjoint_iPos_comp_iPos]
  exact eq_sub_of_add_eq' hsum

private lemma hankel₂_identity {U : Hz →L[ℂ] Hz}
    (hU_right : U ∘L ContinuousLinearMap.adjoint U = ContinuousLinearMap.id ℂ Hz) :
    ContinuousLinearMap.adjoint
        (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iNeg)) ∘L
      ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iNeg) =
    ContinuousLinearMap.id ℂ H -
      (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) ∘L
        ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) := by
  rw [ContinuousLinearMap.adjoint_adjoint]
  have hsum :
      (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) ∘L
        ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) +
      (ContinuousLinearMap.adjoint iPos ∘L U ∘L iNeg) ∘L
        ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iNeg) =
      ContinuousLinearMap.id ℂ H := by
    calc (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) ∘L
          ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos) +
        (ContinuousLinearMap.adjoint iPos ∘L U ∘L iNeg) ∘L
          ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint iPos ∘L U ∘L iNeg)
        = ContinuousLinearMap.adjoint iPos ∘L U ∘L
            (iPos ∘L ContinuousLinearMap.adjoint iPos +
              iNeg ∘L ContinuousLinearMap.adjoint iNeg) ∘L ContinuousLinearMap.adjoint U ∘L iPos := by
          simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
            ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
            ContinuousLinearMap.comp_assoc]
      _ = ContinuousLinearMap.adjoint iPos ∘L (U ∘L ContinuousLinearMap.adjoint U) ∘L iPos := by
          rw [iPos_proj_add_iNeg_proj, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
      _ = ContinuousLinearMap.id ℂ H := by
          rw [hU_right, ContinuousLinearMap.id_comp, adjoint_iPos_comp_iPos]
  exact eq_sub_of_add_eq' hsum

theorem main_proof :
    ∀ (a : ℤ → ℂ),
      Summable (fun n : ℤ => (|n| : ℝ) * ‖a n‖ ^ 2) →
      (∀ k : ℤ, HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0)) →
      ∃ m : ℤ, HasSum (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) (m : ℝ) := by
  intro a ha_mom ha_orth
  let U : Hz →L[ℂ] Hz := convOp a ha_orth
  let A : H →L[ℂ] H := ContinuousLinearMap.adjoint iPos ∘L U ∘L iPos
  let B₁ : H →L[ℂ] H := ContinuousLinearMap.adjoint iNeg ∘L U ∘L iPos
  let B₂ : H →L[ℂ] H := ContinuousLinearMap.adjoint iPos ∘L U ∘L iNeg
  have hK₁_eq : ContinuousLinearMap.adjoint B₁ ∘L B₁ =
      ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A :=
    hankel₁_identity (adjoint_convOp_comp_convOp a ha_orth)
  have hK₂_eq : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint B₂) ∘L
        ContinuousLinearMap.adjoint B₂ =
      ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A :=
    hankel₂_identity (convOp_comp_adjoint_convOp a ha_orth)
  have hB₁_entry : ∀ n m : ℕ, B₁ (eN n) m = a (-(((m + n : ℕ) : ℤ) + 1)) := fun n m => by
    calc B₁ (eN n) m
        = ⟪eN m, ContinuousLinearMap.adjoint iNeg (U (iPos (eN n)))⟫_ℂ := (eN_inner_left m _).symm
      _ = ⟪iNeg (eN m), U (iPos (eN n))⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right iNeg (eN m) (U (iPos (eN n)))
      _ = ⟪eZ (-((m : ℤ) + 1)), shiftVec a (ha_norm_sq_hasSum a ha_orth).summable (n : ℤ)⟫_ℂ := by
          dsimp only [U]
          rw [iNeg_eN, iPos_eN, convOp_eZ]
      _ = shiftVec a (ha_norm_sq_hasSum a ha_orth).summable (n : ℤ) (-((m : ℤ) + 1)) :=
          eZ_inner_left _ _
      _ = a (-((m : ℤ) + 1) - (n : ℤ)) := rfl
      _ = a (-(((m + n : ℕ) : ℤ) + 1)) := by congr 1; push_cast; ring
  have hB₂_entry : ∀ n m : ℕ,
      (ContinuousLinearMap.adjoint B₂ (eN n)) m =
        starRingEnd ℂ (a (((m + n : ℕ) : ℤ) + 1)) := fun n m => by
    calc (ContinuousLinearMap.adjoint B₂ (eN n)) m
        = ⟪eN m, ContinuousLinearMap.adjoint B₂ (eN n)⟫_ℂ := (eN_inner_left m _).symm
      _ = ⟪B₂ (eN m), eN n⟫_ℂ := ContinuousLinearMap.adjoint_inner_right B₂ (eN m) (eN n)
      _ = ⟪U (iNeg (eN m)), iPos (eN n)⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_left iPos (eN n) (U (iNeg (eN m)))
      _ = ⟪shiftVec a (ha_norm_sq_hasSum a ha_orth).summable (-((m : ℤ) + 1)), eZ (n : ℤ)⟫_ℂ := by
          dsimp only [U]
          rw [iNeg_eN, iPos_eN, convOp_eZ]
      _ = starRingEnd ℂ
            (shiftVec a (ha_norm_sq_hasSum a ha_orth).summable (-((m : ℤ) + 1)) (n : ℤ)) :=
          eZ_inner_right _ _
      _ = starRingEnd ℂ (a ((n : ℤ) - (-((m : ℤ) + 1)))) := rfl
      _ = starRingEnd ℂ (a (((m + n : ℕ) : ℤ) + 1)) := by congr 2; push_cast; ring
  let fNeg : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * ‖a (-((k : ℤ) + 1))‖ ^ 2
  let fPos : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * ‖a ((k : ℤ) + 1)‖ ^ 2
  have hfNeg_summ : Summable fNeg := by
    have hinj : Function.Injective (fun k : ℕ => -((k : ℤ) + 1)) := fun k₁ k₂ h => by
      dsimp only at h
      omega
    refine (ha_mom.comp_injective hinj).congr fun k => ?_
    dsimp [fNeg]
    have habs : |((-((k : ℤ) + 1) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [habs]
  have hfPos_summ : Summable fPos := by
    have hinj : Function.Injective (fun k : ℕ => ((k : ℤ) + 1)) := fun k₁ k₂ h => by
      dsimp only at h
      omega
    refine (ha_mom.comp_injective hinj).congr fun k => ?_
    dsimp [fPos]
    have habs : |(((k : ℤ) + 1 : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
    rw [habs]
  let T₁ : ℝ := ∑' k : ℕ, fNeg k
  let T₂ : ℝ := ∑' k : ℕ, fPos k
  have hT₁_nonneg : 0 ≤ T₁ := tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hT₂_nonneg : 0 ≤ T₂ := tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hB₁_hs : HasSum (fun n : ℕ => ‖B₁ (eN n)‖ ^ 2) T₁ := by
    refine hasSum_of_ennreal_tsum_ofReal (fun _ => sq_nonneg _) hT₁_nonneg ?_
    calc (∑' n : ℕ, ENNReal.ofReal (‖B₁ (eN n)‖ ^ 2))
        = ∑' n : ℕ, ENNReal.ofReal (∑' m : ℕ, ‖B₁ (eN n) m‖ ^ 2) :=
          tsum_congr fun n => by rw [norm_sq_eq_tsum_H]
      _ = ∑' n : ℕ, ∑' m : ℕ, ENNReal.ofReal (‖B₁ (eN n) m‖ ^ 2) :=
          tsum_congr fun n => ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
            (hasSum_norm_sq_H (B₁ (eN n))).summable
      _ = ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (‖a (-(((m + n : ℕ) : ℤ) + 1))‖ ^ 2) := by
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun m => tsum_congr fun n => by rw [hB₁_entry]
      _ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (‖a (-((k : ℤ) + 1))‖ ^ 2) :=
          tsum_prod_add_ennreal (fun k => ENNReal.ofReal (‖a (-((k : ℤ) + 1))‖ ^ 2))
      _ = ∑' k : ℕ, ENNReal.ofReal (fNeg k) :=
          tsum_congr fun k => by
            dsimp [fNeg]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal T₁ :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hfNeg_summ).symm
  have hB₂_hs : HasSum (fun n : ℕ => ‖ContinuousLinearMap.adjoint B₂ (eN n)‖ ^ 2) T₂ := by
    refine hasSum_of_ennreal_tsum_ofReal (fun _ => sq_nonneg _) hT₂_nonneg ?_
    calc (∑' n : ℕ, ENNReal.ofReal (‖ContinuousLinearMap.adjoint B₂ (eN n)‖ ^ 2))
        = ∑' n : ℕ, ENNReal.ofReal (∑' m : ℕ, ‖(ContinuousLinearMap.adjoint B₂ (eN n)) m‖ ^ 2) :=
          tsum_congr fun n => by rw [norm_sq_eq_tsum_H]
      _ = ∑' n : ℕ, ∑' m : ℕ, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint B₂ (eN n)) m‖ ^ 2) :=
          tsum_congr fun n => ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
            (hasSum_norm_sq_H (ContinuousLinearMap.adjoint B₂ (eN n))).summable
      _ = ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (‖a (((m + n : ℕ) : ℤ) + 1)‖ ^ 2) := by
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun m => tsum_congr fun n => by
            rw [hB₂_entry, starRingEnd_apply, norm_star]
      _ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (‖a ((k : ℤ) + 1)‖ ^ 2) :=
          tsum_prod_add_ennreal (fun k => ENNReal.ofReal (‖a ((k : ℤ) + 1)‖ ^ 2))
      _ = ∑' k : ℕ, ENNReal.ofReal (fPos k) :=
          tsum_congr fun k => by
            dsimp [fPos]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal T₂ :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hfPos_summ).symm
  have hMain_sum : HasSum (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) (T₂ - T₁) := by
    have hPos : HasSum (fun k : ℕ => (((k : ℤ) + 1 : ℤ) : ℝ) * ‖a ((k : ℤ) + 1)‖ ^ 2) T₂ := by
      refine hfPos_summ.hasSum.congr_fun fun k => ?_
      dsimp [fPos]
      push_cast
      ring
    have hNeg : HasSum (fun k : ℕ => ((-((k : ℤ) + 1) : ℤ) : ℝ) * ‖a (-((k : ℤ) + 1))‖ ^ 2)
        (-T₁) := by
      refine hfNeg_summ.hasSum.neg.congr_fun fun k => ?_
      dsimp [fNeg]
      push_cast
      ring
    have hcomb := HasSum.of_add_one_of_neg_add_one
      (f := fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) hPos hNeg
    have hrhs : T₂ + ((0 : ℤ) : ℝ) * ‖a 0‖ ^ 2 + -T₁ = T₂ - T₁ := by
      simp [sub_eq_add_neg]
    rwa [hrhs] at hcomb
  have hEig₁ : HasSum
      (fun μ : ℂ => μ.re * (Module.finrank ℂ (Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
          Module.End ℂ H)) μ) : ℝ)) T₁ := by
    have h := hasSum_eigenvalues_of_hs B₁ hB₁_hs.summable
    rwa [hB₁_hs.tsum_eq, hK₁_eq] at h
  have hEig₂ : HasSum
      (fun μ : ℂ => μ.re * (Module.finrank ℂ (Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
          Module.End ℂ H)) μ) : ℝ)) T₂ := by
    have h := hasSum_eigenvalues_of_hs (ContinuousLinearMap.adjoint B₂) hB₂_hs.summable
    rwa [hB₂_hs.tsum_eq, hK₂_eq] at h
  have hDiff : HasSum
      (fun μ : ℂ =>
        μ.re * (Module.finrank ℂ (Module.End.eigenspace
          (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
            Module.End ℂ H)) μ) : ℝ) -
        μ.re * (Module.finrank ℂ (Module.End.eigenspace
          (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
            Module.End ℂ H)) μ) : ℝ))
      (T₂ - T₁) := hEig₂.sub hEig₁
  have hSingle : HasSum
      (fun μ : ℂ =>
        μ.re * (Module.finrank ℂ (Module.End.eigenspace
          (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
            Module.End ℂ H)) μ) : ℝ) -
        μ.re * (Module.finrank ℂ (Module.End.eigenspace
          (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
            Module.End ℂ H)) μ) : ℝ))
      ((1 : ℂ).re * (Module.finrank ℂ (Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
          Module.End ℂ H)) 1) : ℝ) -
       (1 : ℂ).re * (Module.finrank ℂ (Module.End.eigenspace
        (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
          Module.End ℂ H)) 1) : ℝ)) := by
    refine hasSum_single (1 : ℂ) fun μ hμ => ?_
    rw [(eigenspaceEquiv A hμ).finrank_eq, sub_self]
  have hT_eq : T₂ - T₁ =
      (((Module.finrank ℂ (Module.End.eigenspace
          (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
            Module.End ℂ H)) 1) : ℤ) -
        (Module.finrank ℂ (Module.End.eigenspace
          (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
            Module.End ℂ H)) 1) : ℤ) : ℤ) : ℝ) := by
    have huniq := hDiff.unique hSingle
    simpa [Complex.one_re] using huniq
  refine ⟨(Module.finrank ℂ (Module.End.eigenspace
      (((ContinuousLinearMap.id ℂ H - A ∘L ContinuousLinearMap.adjoint A : H →L[ℂ] H) :
        Module.End ℂ H)) 1) : ℤ) -
    (Module.finrank ℂ (Module.End.eigenspace
      (((ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint A ∘L A : H →L[ℂ] H) :
        Module.End ℂ H)) 1) : ℤ), ?_⟩
  rwa [hT_eq] at hMain_sum

end

end OMA.S_mo_255343_proof

theorem OMA.solution : type_of% @OMA.S_mo_255343.main :=
  OMA.S_mo_255343_proof.main_proof
