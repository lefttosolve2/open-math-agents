import OMAStatements.S_mo_324669

open OMA.S_mo_324669 Filter Topology
open scoped ENNReal NNReal

section Helpers

private lemma cut_apply_coord (n : ℕ) (x : H) (k : ℕ) :
    (cut n x) k = if k < n then x k else 0 := by
  simp only [cut, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, lp.evalCLM]
  change (∑ i ∈ Finset.range n, lp.single (2 : ℝ≥0∞) i (x i)) k = _
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Pi.single_apply]
  by_cases hk : k < n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b < n := Finset.mem_range.mp hb
    have hbk : k ≠ b := fun h => hk (h ▸ hbn)
    simp [hbk]

private lemma norm_cut_le (n : ℕ) : ‖cut n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) fun s => ?_
  calc ∑ i ∈ s, ‖(cut n x) i‖ ^ (2 : ℝ≥0∞).toReal
    _ ≤ ∑ i ∈ s, ‖x i‖ ^ (2 : ℝ≥0∞).toReal := Finset.sum_le_sum fun i _ => by
      simp only [cut_apply_coord]
      split_ifs <;> simp
    _ ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow (by norm_num) x s

private lemma norm_id_sub_cut_le (n : ℕ) : ‖(1 : H →L[ℂ] H) - cut n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 : ‖x - ∑ i ∈ Finset.range n, lp.single (2 : ℝ≥0∞) i (x i)‖ ^ (2 : ℝ≥0∞).toReal =
      ‖x‖ ^ (2 : ℝ≥0∞).toReal - ∑ i ∈ Finset.range n, ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_compl_sum_single hp x (Finset.range n)
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hcut : ((1 : H →L[ℂ] H) - cut n) x =
      x - ∑ i ∈ Finset.range n, lp.single (2 : ℝ≥0∞) i (x i) := by
    ext k
    simp [cut, lp.evalCLM]
  rw [hcut]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hpow : ‖x - ∑ i ∈ Finset.range n, lp.single (2 : ℝ≥0∞) i (x i)‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
    rw [← h2, h1]
    linarith
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num : (0 : ℝ) < 2)).mp hpow

private lemma tendsto_id_sub_cut (x : H) :
    Tendsto (fun n => ((1 : H →L[ℂ] H) - cut n) x) atTop (𝓝 0) := by
  have hs : HasSum (fun i : ℕ => lp.single (2 : ℝ≥0∞) i (x i)) x :=
    lp.hasSum_single (by norm_num) x
  have hcut : Tendsto (fun n => cut n x) atTop (𝓝 x) := by
    simpa [cut, lp.evalCLM] using hs.tendsto_sum_nat
  have hsub : Tendsto (fun n => x - cut n x) atTop (𝓝 (x - x)) := tendsto_const_nhds.sub hcut
  rw [sub_self] at hsub
  simpa using hsub

private lemma cut_adjoint (n : ℕ) : (cut n).adjoint = cut n := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext i
  simp only [cut_apply_coord]
  split_ifs <;> simp

private lemma id_adjoint : (1 : H →L[ℂ] H).adjoint = 1 := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rfl

private lemma totallyBounded_subset_balls {α : Type*} [PseudoMetricSpace α] {s : Set α}
    (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set α, t ⊆ s ∧ t.Finite ∧ s ⊆ ⋃ y ∈ t, Metric.ball y ε := by
  obtain ⟨u, hu_fin, hu_cov⟩ := Metric.totallyBounded_iff.mp hs (ε / 2) (by positivity)
  let u' := { y ∈ u | (s ∩ Metric.ball y (ε / 2)).Nonempty }
  have hu'_fin : u'.Finite := hu_fin.subset (fun _ hy => hy.1)
  choose g hg using fun y (hy : y ∈ u') => hy.2
  let t : Set α := (fun y : u' => g y.1 y.2) '' Set.univ
  refine ⟨t, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨y, hy⟩, -, rfl⟩
    exact (hg y hy).1
  · have : Finite u' := hu'_fin
    exact Set.finite_univ.image _
  · intro x hx
    obtain ⟨y, hy_u, hxy⟩ := Set.mem_iUnion₂.mp (hu_cov hx)
    have hy_u' : y ∈ u' := ⟨hy_u, ⟨x, hx, hxy⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨g y hy_u', ⟨⟨y, hy_u'⟩, trivial, rfl⟩, ?_⟩
    have hgy : dist (g y hy_u') y < ε / 2 := (hg y hy_u').2
    have hxy' : dist x y < ε / 2 := hxy
    calc dist x (g y hy_u') ≤ dist x y + dist y (g y hy_u') := dist_triangle _ _ _
      _ = dist x y + dist (g y hy_u') y := by rw [dist_comm y]
      _ < ε / 2 + ε / 2 := add_lt_add hxy' hgy
      _ = ε := add_halves ε

private lemma tendsto_comp_compact_of_strong {P : ℕ → H →L[ℂ] H}
    (hP_norm : ∀ n, ‖P n‖ ≤ 1) (hP_pt : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 0))
    {S : H →L[ℂ] H} (hS : IsCompactOperator S) :
    Tendsto (fun n => P n ∘L S) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨K, hK, hKS⟩ := hS.image_closedBall_subset_compact 1
  obtain ⟨t, _, ht_fin, ht⟩ := totallyBounded_subset_balls hK.totallyBounded (by positivity : 0 < ε / 3)
  have ht_pt : ∀ᶠ n in atTop, ∀ y ∈ ht_fin.toFinset, ‖P n y‖ < ε / 3 := by
    rw [eventually_all_finset]
    intro y _
    exact (NormedAddGroup.tendsto_nhds_zero.mp (hP_pt y)) (ε / 3) (by positivity)
  refine ht_pt.mono fun n hn => ?_
  calc ‖P n ∘L S‖
    _ ≤ 2 * (ε / 3) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      by_cases hx : ‖x‖ = 0
      · simp [norm_eq_zero.mp hx]
      · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
        set u : H := ‖x‖⁻¹ • x
        have hu : u ∈ Metric.closedBall (0 : H) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hxpos.ne']
        have hSu : S u ∈ K := hKS ⟨u, hu, rfl⟩
        obtain ⟨y, hy_mem, hy_dist⟩ := Set.mem_iUnion₂.mp (ht hSu)
        have hPny : ‖P n y‖ < ε / 3 := hn y (ht_fin.mem_toFinset.mpr hy_mem)
        have hSu_bound : ‖P n (S u)‖ ≤ 2 * (ε / 3) := by
          calc ‖P n (S u)‖
            _ = ‖P n (S u - y) + P n y‖ := by simp [map_sub]
            _ ≤ ‖P n (S u - y)‖ + ‖P n y‖ := norm_add_le _ _
            _ ≤ ‖P n‖ * ‖S u - y‖ + ‖P n y‖ := by gcongr; exact (P n).le_opNorm _
            _ ≤ 1 * (ε / 3) + ε / 3 := by
              gcongr
              · exact hP_norm n
              · rw [← dist_eq_norm]
                exact (Metric.mem_ball.mp hy_dist).le
            _ = 2 * (ε / 3) := by ring
        have hux : S x = ‖x‖ • S u := by
          dsimp [u]
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
            map_smul, smul_smul]
          simp only [← map_mul, mul_inv_cancel₀ hxpos.ne', map_one, one_smul]
        calc ‖(P n ∘L S) x‖
          _ = ‖‖x‖ • P n (S u)‖ := by
            rw [ContinuousLinearMap.comp_apply, hux, RCLike.real_smul_eq_coe_smul (K := ℂ),
              map_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
          _ = ‖x‖ * ‖P n (S u)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
          _ ≤ ‖x‖ * (2 * (ε / 3)) := by gcongr
          _ = 2 * (ε / 3) * ‖x‖ := by ring
    _ < ε := by linarith

private lemma isCompactOperator_adjoint {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    IsCompactOperator (T.adjoint : H →L[ℂ] H) := by
  change IsCompactOperator (T.adjoint : H →L[ℂ] H).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T.adjoint : H →L[ℂ] H).toLinearMap zero_lt_one]
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closure
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨K, hK, hKT⟩ := hT.image_closedBall_subset_compact ‖T.adjoint‖
  have hTT_sub : (fun x => T (T.adjoint x)) '' Metric.closedBall 0 1 ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    refine hKT ⟨T.adjoint x, ?_, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    calc ‖T.adjoint x‖ ≤ ‖T.adjoint‖ * ‖x‖ := T.adjoint.le_opNorm x
      _ ≤ ‖T.adjoint‖ * 1 := by gcongr
      _ = ‖T.adjoint‖ := mul_one _
  have hTB : TotallyBounded ((fun x => T (T.adjoint x)) '' Metric.closedBall 0 1) :=
    hK.totallyBounded.subset hTT_sub
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    totallyBounded_subset_balls hTB (by positivity : 0 < ε ^ 2 / 4)
  choose g hg_mem hg_eq using fun y (hy : y ∈ t) => ht_sub hy
  refine ⟨(fun y : t => T.adjoint (g y.1 y.2)) '' Set.univ, ?_, ?_⟩
  · have : Finite t := ht_fin
    exact Set.finite_univ.image _
  · intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    have hTx_mem : T (T.adjoint x) ∈ (fun x => T (T.adjoint x)) '' Metric.closedBall 0 1 :=
      ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (ht_cov hTx_mem)
    refine Set.mem_iUnion₂.mpr ⟨T.adjoint (g y hy), ⟨⟨y, hy⟩, trivial, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hdist ⊢
    have hsq : ‖T.adjoint x - T.adjoint (g y hy)‖ ^ 2 ≤ 2 * (ε ^ 2 / 4) := by
      have hre : ‖T.adjoint (x - g y hy)‖ ^ 2 =
          RCLike.re (inner ℂ (T (T.adjoint (x - g y hy))) (x - g y hy)) := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_adjoint, ← inner_conj_symm, RCLike.conj_re]
      rw [← map_sub, hre]
      have hnorm_TT : ‖T (T.adjoint (x - g y hy))‖ ≤ ε ^ 2 / 4 := by
        have hgy : T (T.adjoint (g y hy)) = y := hg_eq y hy
        calc ‖T (T.adjoint (x - g y hy))‖
          _ = ‖T (T.adjoint x) - T (T.adjoint (g y hy))‖ := by rw [map_sub, map_sub]
          _ = ‖T (T.adjoint x) - y‖ := by rw [hgy]
          _ ≤ ε ^ 2 / 4 := hdist.le
      have hnorm_diff : ‖x - g y hy‖ ≤ 2 := by
        calc ‖x - g y hy‖ ≤ ‖x‖ + ‖g y hy‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (mem_closedBall_zero_iff.mp hx)
            (mem_closedBall_zero_iff.mp (hg_mem y hy))
          _ = 2 := by norm_num
      calc RCLike.re (inner ℂ (T (T.adjoint (x - g y hy))) (x - g y hy))
        _ ≤ ‖inner ℂ (T (T.adjoint (x - g y hy))) (x - g y hy)‖ := RCLike.re_le_norm _
        _ ≤ ‖T (T.adjoint (x - g y hy))‖ * ‖x - g y hy‖ := norm_inner_le_norm _ _
        _ ≤ (ε ^ 2 / 4) * 2 := mul_le_mul hnorm_TT hnorm_diff (norm_nonneg _) (by positivity)
        _ = 2 * (ε ^ 2 / 4) := by ring
    have hsq_lt : ‖T.adjoint x - T.adjoint (g y hy)‖ ^ 2 < ε ^ 2 := by linarith [sq_pos_of_pos hε]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt

private lemma tendsto_sectionOp {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    Tendsto (fun n => sectionOp T n) atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => ((1 : H →L[ℂ] H) - cut n) ∘L T) atTop (𝓝 0) :=
    tendsto_comp_compact_of_strong norm_id_sub_cut_le tendsto_id_sub_cut hT
  have h2 : Tendsto (fun n => ((1 : H →L[ℂ] H) - cut n) ∘L T.adjoint) atTop (𝓝 0) :=
    tendsto_comp_compact_of_strong norm_id_sub_cut_le tendsto_id_sub_cut (isCompactOperator_adjoint hT)
  have h2' : Tendsto (fun n => ‖T ∘L ((1 : H →L[ℂ] H) - cut n)‖) atTop (𝓝 0) := by
    have heq : ∀ n, ‖T ∘L ((1 : H →L[ℂ] H) - cut n)‖ = ‖((1 : H →L[ℂ] H) - cut n) ∘L T.adjoint‖ := by
      intro n
      rw [← (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).norm_map
        (T ∘L ((1 : H →L[ℂ] H) - cut n)), ContinuousLinearMap.adjoint_comp,
        map_sub, id_adjoint, cut_adjoint]
    simp_rw [heq]
    simpa using h2.norm
  have h1' : Tendsto (fun n => ‖((1 : H →L[ℂ] H) - cut n) ∘L T‖) atTop (𝓝 0) := by
    simpa using h1.norm
  have hadd : Tendsto (fun n => ‖T ∘L ((1 : H →L[ℂ] H) - cut n)‖ + ‖((1 : H →L[ℂ] H) - cut n) ∘L T‖)
      atTop (𝓝 0) := by
    simpa using h2'.add h1'
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hadd
  have hsplit : sectionOp T n - T =
      -(cut n ∘L (T ∘L ((1 : H →L[ℂ] H) - cut n))) - (((1 : H →L[ℂ] H) - cut n) ∘L T) := by
    ext x
    simp only [sectionOp, sub_apply, neg_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub]
    abel_nf
  rw [hsplit]
  calc ‖-(cut n ∘L (T ∘L ((1 : H →L[ℂ] H) - cut n))) - (((1 : H →L[ℂ] H) - cut n) ∘L T)‖
    _ ≤ ‖-(cut n ∘L (T ∘L ((1 : H →L[ℂ] H) - cut n)))‖ + ‖((1 : H →L[ℂ] H) - cut n) ∘L T‖ :=
      norm_sub_le _ _
    _ = ‖cut n ∘L (T ∘L ((1 : H →L[ℂ] H) - cut n))‖ + ‖((1 : H →L[ℂ] H) - cut n) ∘L T‖ := by
      rw [norm_neg]
    _ ≤ ‖cut n‖ * ‖T ∘L ((1 : H →L[ℂ] H) - cut n)‖ + ‖((1 : H →L[ℂ] H) - cut n) ∘L T‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T ∘L ((1 : H →L[ℂ] H) - cut n)‖ + ‖((1 : H →L[ℂ] H) - cut n) ∘L T‖ := by
      gcongr
      exact norm_cut_le n
    _ = ‖T ∘L ((1 : H →L[ℂ] H) - cut n)‖ + ‖((1 : H →L[ℂ] H) - cut n) ∘L T‖ := by
      rw [one_mul]

private lemma isCompactOperator_sectionOp {T : H →L[ℂ] H} (hT : IsCompactOperator T) (n : ℕ) :
    IsCompactOperator (sectionOp T n) :=
  (hT.comp_clm (cut n)).clm_comp (cut n)

private lemma hasEigenvalue_sectionOp_zero (T : H →L[ℂ] H) (n : ℕ) :
    Module.End.HasEigenvalue (sectionOp T n).toLinearMap 0 := by
  let e : H := lp.single (E := fun _ : ℕ => ℂ) (2 : ℝ≥0∞) n (1 : ℂ)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := e) ⟨?_, ?_⟩
  · rw [Module.End.mem_genEigenspace_one]
    have hcut : cut n e = 0 := by
      ext k
      simp only [cut_apply_coord, lp.coeFn_zero, Pi.zero_apply, e, lp.coeFn_single, Pi.single_apply]
      split_ifs with hk hkn <;> simp_all [Nat.ne_of_lt]
    simp [sectionOp, hcut]
  · intro h0
    have h1 : e n = 0 := by rw [h0]; rfl
    simp [e, lp.single_apply] at h1

private lemma hasFiniteRange_cut (n : ℕ) : (cut n).toLinearMap.HasFiniteRange := by
  have hcut : (cut n).toLinearMap =
      ∑ i ∈ Finset.range n, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i).toLinearMap ∘ₗ
        (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).toLinearMap := by
    ext x
    simp [cut]
  rw [hcut]
  refine Finset.sum_induction _ (fun f => LinearMap.HasFiniteRange f) (fun _ _ ha hb => ha.add hb)
    LinearMap.HasFiniteRange.zero fun i _ => ?_
  exact (LinearMap.HasFiniteRange.of_isNoetherian_rng).comp_left _

private lemma hasFiniteRange_sectionOp (T : H →L[ℂ] H) (n : ℕ) :
    (sectionOp T n).toLinearMap.HasFiniteRange := by
  have hsec : (sectionOp T n).toLinearMap =
      ((cut n).comp T).toLinearMap ∘ₗ (cut n).toLinearMap := rfl
  rw [hsec]
  exact (hasFiniteRange_cut n).comp_left _

private lemma nontrivial_H : Nontrivial H := by
  refine ⟨⟨lp.single (E := fun _ : ℕ => ℂ) (2 : ℝ≥0∞) 0 (1 : ℂ), 0, fun h => ?_⟩⟩
  have h1 : (lp.single (E := fun _ : ℕ => ℂ) (2 : ℝ≥0∞) 0 (1 : ℂ)) 0 = (0 : H) 0 := by rw [h]
  simp [lp.single_apply] at h1

private lemma isClosed_range_sub {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    {μ : ℂ} (hμ : μ ≠ 0) :
    IsClosed (((μ • (1 : H →L[ℂ] H) - T).range : Submodule ℂ H) : Set H) := by
  haveI : Nontrivial H := nontrivial_H
  have htend : Tendsto (fun n => ‖T - sectionOp T n‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_sectionOp hT))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((NormedAddGroup.tendsto_nhds_zero.mp htend) ‖μ‖ (norm_pos_iff.mpr hμ))
  have hN0 : ‖T - sectionOp T N‖ < ‖μ‖ := by simpa using hN N le_rfl
  let U : H →L[ℂ] H := μ • 1 - (T - sectionOp T N)
  let μu : (H →L[ℂ] H)ˣ :=
    Units.map (algebraMap ℂ (H →L[ℂ] H)).toMonoidHom (Units.mk0 μ hμ)
  have hμu_val : (μu : H →L[ℂ] H) = μ • 1 := by
    simp [μu, Algebra.algebraMap_eq_smul_one]
  have hμu_inv_norm : ‖(↑μu⁻¹ : H →L[ℂ] H)‖ ≤ ‖μ‖⁻¹ := by
    have hinv : (↑μu⁻¹ : H →L[ℂ] H) = μ⁻¹ • (1 : H →L[ℂ] H) := by
      simp [μu, Algebra.algebraMap_eq_smul_one]
    rw [hinv, norm_smul, norm_inv]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg μ)) ContinuousLinearMap.norm_id_le
  have hU_pert : ‖-(T - sectionOp T N)‖ < ‖(↑μu⁻¹ : H →L[ℂ] H)‖⁻¹ := by
    rw [norm_neg]
    have hpos : 0 < ‖(↑μu⁻¹ : H →L[ℂ] H)‖ := Units.norm_pos μu⁻¹
    exact lt_of_lt_of_le hN0 ((le_inv_comm₀ hpos (norm_pos_iff.mpr hμ)).mp hμu_inv_norm)
  let Uu : (H →L[ℂ] H)ˣ := μu.add (-(T - sectionOp T N)) hU_pert
  have hUu_val : (Uu : H →L[ℂ] H) = U := by
    simp [Uu, U, hμu_val, sub_eq_add_neg]
  have hU_unit : IsUnit U := hUu_val ▸ Uu.isUnit
  have hU_bij : Function.Bijective U := ContinuousLinearMap.isUnit_iff_bijective.mp hU_unit
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective U
    (LinearMap.ker_eq_bot.mpr hU_bij.1) (LinearMap.range_eq_top.mpr hU_bij.2)
  have hU_strict : Topology.IsStrictMap U := by
    simpa [e] using e.isHomeomorph.isEmbedding.isStrictMap
  have hU_closed : IsClosed ((U.range : Submodule ℂ H) : Set H) := by
    have htop : (U.range : Submodule ℂ H) = ⊤ := LinearMap.range_eq_top.mpr hU_bij.2
    rw [htop]
    exact isClosed_univ
  let heq_setoid := LinearMap.FiniteRangeSetoid.setoid (K := ℂ) (V := H) (V₂ := H)
  letI := heq_setoid
  have hequiv : (μ • (1 : H →L[ℂ] H) - T).toLinearMap ≈ U.toLinearMap := by
    rw [LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
    have hsub : (μ • (1 : H →L[ℂ] H) - T).toLinearMap - U.toLinearMap =
        -(sectionOp T N).toLinearMap := by
      ext x
      simp [U]
    rw [hsub]
    exact (hasFiniteRange_sectionOp T N).neg
  have hiff := ContinuousLinearMap.isStrictMap_isClosed_range_iff_of_finiteRangeSetoid
    (μ • (1 : H →L[ℂ] H) - T) U hequiv
  exact (hiff.mpr ⟨hU_strict, hU_closed⟩).2

private lemma isolated_in_spectrum {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    {μ : ℂ} (hμ : μ ≠ 0) :
    ∃ r > 0, r < ‖μ‖ ∧ (Metric.closedBall μ r \ {μ}) ⊆ resolventSet ℂ T := by
  by_contra! hnot
  have hstep : ∀ (r : ℝ), 0 < r → r < ‖μ‖ →
      ∃ w, w ∈ Metric.closedBall μ r \ {μ} ∧ w ∈ spectrum ℂ T := by
    intro r hr0 hrμ
    obtain ⟨w, hw, hwnot⟩ := Set.not_subset.mp (hnot r hr0 hrμ)
    exact ⟨w, hw, hwnot⟩
  have hz_seq : ∃ z : ℕ → ℂ, (∀ k, z k ∈ spectrum ℂ T) ∧ (∀ k, z k ≠ μ) ∧
      (∀ k, ‖z k - μ‖ ≤ ‖μ‖ / 2) ∧ (∀ k, ‖z (k + 1) - μ‖ ≤ ‖z k - μ‖ / 2) := by
    let SpecPt := { w : ℂ // w ∈ spectrum ℂ T ∧ w ≠ μ ∧ ‖w - μ‖ ≤ ‖μ‖ / 2 }
    have h0_ex := hstep (‖μ‖ / 2) (by positivity) (by linarith [norm_pos_iff.mpr hμ])
    let z0 : SpecPt :=
      ⟨Classical.choose h0_ex, (Classical.choose_spec h0_ex).2,
        (Classical.choose_spec h0_ex).1.2,
        by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp (Classical.choose_spec h0_ex).1.1⟩
    let nextWithBound (k : ℕ) (cur : SpecPt) :
        { p : SpecPt // ‖p.1 - μ‖ ≤ ‖cur.1 - μ‖ / 2 } :=
      let r : ℝ := min (‖cur.1 - μ‖ / 2) (1 / ((k : ℝ) + 2))
      have hr0 : 0 < r := lt_min (by have := sub_ne_zero.mpr cur.2.2.1; positivity) (by positivity)
      have hrμ : r < ‖μ‖ := by
        have h1 : ‖cur.1 - μ‖ / 2 ≤ (‖μ‖ / 2) / 2 := by linarith [cur.2.2.2]
        have h2 : (‖μ‖ / 2) / 2 < ‖μ‖ := by linarith [norm_pos_iff.mpr hμ]
        exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt h1 h2)
      have hex := hstep r hr0 hrμ
      have hle : ‖Classical.choose hex - μ‖ ≤ r := by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.mp (Classical.choose_spec hex).1.1
      ⟨⟨Classical.choose hex, (Classical.choose_spec hex).2, (Classical.choose_spec hex).1.2,
        hle.trans (le_trans (min_le_left _ _) (by linarith [cur.2.2.2]))⟩,
        hle.trans (min_le_left _ _)⟩
    let seq : ℕ → SpecPt := Nat.rec z0 (fun k cur => (nextWithBound k cur).1)
    exact ⟨fun k => (seq k).1, fun k => (seq k).2.1, fun k => (seq k).2.2.1,
      fun k => (seq k).2.2.2, fun k => (nextWithBound k (seq k)).2⟩
  obtain ⟨z, hz_spec, hz_neμ, hz_bound, hz_succ⟩ := hz_seq
  have hz_strict : StrictAnti fun k => ‖z k - μ‖ :=
    strictAnti_nat_of_succ_lt fun k => by
      have hne : 0 < ‖z k - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_neμ k))
      linarith [hz_succ k]
  have hz_inj : Function.Injective z := fun i j hij => by
    by_contra hne
    have h_eq : ‖z i - μ‖ = ‖z j - μ‖ := by rw [hij]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hz_strict hlt).ne h_eq.symm
    · exact (hz_strict hgt).ne h_eq
  have hz_ne0 : ∀ k, z k ≠ 0 := fun k hk => by
    have h1 := hz_bound k
    rw [hk, zero_sub, norm_neg] at h1
    linarith [norm_pos_iff.mpr hμ]
  have hz_ge : ∀ k, ‖μ‖ / 2 ≤ ‖z k‖ := fun k => by
    have h1 := norm_sub_norm_le μ (z k)
    have h2 : ‖μ - z k‖ ≤ ‖μ‖ / 2 := by
      rw [norm_sub_rev]
      exact hz_bound k
    linarith
  have hz_ev : ∀ k, Module.End.HasEigenvalue T.toLinearMap (z k) := fun k =>
    (hT.hasEigenvalue_iff_mem_spectrum (hz_ne0 k)).mpr (hz_spec k)
  choose v hv_mem hv_ne using fun k => Module.End.HasEigenvalue.exists_hasEigenvector (hz_ev k)
  have hv_apply : ∀ k, T (v k) = z k • v k := fun k => by
    have hmem := hv_mem k
    rw [Module.End.mem_genEigenspace_one] at hmem
    exact hmem
  have hv_indep : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' T.toLinearMap z hz_inj v fun k =>
      ⟨hv_mem k, hv_ne k⟩
  let E : ℕ → Submodule ℂ H := fun n => Submodule.span ℂ (v '' { j | j ≤ n })
  have hE_mono : ∀ {a b}, a ≤ b → E a ≤ E b := fun hab =>
    Submodule.span_mono (Set.image_mono fun _ hj => Nat.le_trans (Set.mem_ofPred.mp hj) hab)
  have hE_closed : ∀ n, IsClosed ((E n : Set H)) := fun n => by
    have hfin : ({ j : ℕ | j ≤ n }).Finite := Set.finite_le_nat n
    haveI : FiniteDimensional ℂ (E n) :=
      FiniteDimensional.span_of_finite ℂ (hfin.image v)
    exact (E n).closed_of_finiteDimensional
  have hE_not : ∀ n, v (n + 1) ∈ E (n + 1) ∧ v (n + 1) ∉ E n := fun n => by
    refine ⟨Submodule.subset_span ⟨n + 1, Set.mem_ofPred.mpr le_rfl, rfl⟩, ?_⟩
    exact hv_indep.notMem_span_image (by simp)
  have hy_ex : ∀ n, ∃ y ∈ E (n + 1), ‖y‖ ≤ 3 ∧ ∀ w ∈ E n, 1 ≤ ‖y - w‖ := fun n => by
    have h1 : IsClosed (((E n).comap (E (n + 1)).subtype : Submodule ℂ (E (n + 1))) : Set (E (n + 1))) :=
      (hE_closed n).preimage continuous_subtype_val
    have h2 : ∃ x : E (n + 1), x ∉ (E n).comap (E (n + 1)).subtype :=
      ⟨⟨v (n + 1), (hE_not n).1⟩, (hE_not n).2⟩
    obtain ⟨⟨y, hyE⟩, hy_norm, hy_dist⟩ :=
      riesz_lemma_of_norm_lt (c := (2 : ℂ)) (by norm_num) (R := 3) (by norm_num) h1 h2
    refine ⟨y, hyE, hy_norm, fun w hw => ?_⟩
    exact hy_dist ⟨w, hE_mono (Nat.le_succ n) hw⟩ hw
  choose y hy_mem hy_norm hy_dist using hy_ex
  have hTy_sub : ∀ n, T (y n) - z (n + 1) • y n ∈ E n := fun n => by
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
      have : T (a + b) - z (n + 1) • (a + b) = (T a - z (n + 1) • a) + (T b - z (n + 1) • b) := by
        simp [map_add, smul_add]; abel
      rw [this]; exact Submodule.add_mem _ ha hb) (fun c a _ ha => by
      have : T (c • a) - z (n + 1) • (c • a) = c • (T a - z (n + 1) • a) := by
        simp [map_smul]; module
      rw [this]; exact Submodule.smul_mem _ c ha) (hy_mem n)
    rintro _ ⟨j, hj, rfl⟩
    rw [hv_apply j, ← sub_smul]
    rcases lt_or_eq_of_le (Set.mem_ofPred.mp hj) with hj_lt | rfl
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Set.mem_ofPred.mpr (Nat.lt_succ_iff.mp hj_lt), rfl⟩)
    · simp
  have hTy_mem : ∀ m, T (y m) ∈ E (m + 1) := fun m => by
    have hsub := hTy_sub m
    have h1 : T (y m) - z (m + 1) • y m ∈ E (m + 1) := hE_mono (Nat.le_succ m) hsub
    have h2 : z (m + 1) • y m ∈ E (m + 1) := Submodule.smul_mem _ _ (hy_mem m)
    have h3 := Submodule.add_mem _ h1 h2
    rw [sub_add_cancel] at h3
    exact h3
  have hpair : Pairwise fun m n => ‖μ‖ / 2 ≤ ‖T (y m) - T (y n)‖ := by
    have hsym : Std.Symm fun m n => ‖μ‖ / 2 ≤ ‖T (y m) - T (y n)‖ := by
      refine ⟨fun m n h => ?_⟩
      rw [norm_sub_rev]
      exact h
    refine Pairwise.of_lt fun m n hmn => ?_
    have hTy_m : T (y m) ∈ E n := hE_mono hmn (hTy_mem m)
    let w : H := (z (n + 1))⁻¹ • (z (n + 1) • y n - T (y n) + T (y m))
    have hw_mem : w ∈ E n := by
      have hneg := Submodule.neg_mem _ (hTy_sub n)
      rw [neg_sub] at hneg
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hneg hTy_m)
    have hdiff : z (n + 1) • (y n - w) = T (y n) - T (y m) := by
      simp only [w, smul_sub, smul_inv_smul₀ (hz_ne0 (n + 1))]
      abel
    rw [norm_sub_rev, ← hdiff, norm_smul]
    calc ‖μ‖ / 2 = (‖μ‖ / 2) * 1 := by ring
      _ ≤ ‖z (n + 1)‖ * ‖y n - w‖ := by
        exact mul_le_mul (hz_ge (n + 1)) (hy_dist n w hw_mem) zero_le_one (norm_nonneg _)
  obtain ⟨K, hK, hKT⟩ := hT.image_closedBall_subset_compact 3
  obtain ⟨y₀, _, ψ, hψ, hψy⟩ :=
    hK.tendsto_subseq fun n => hKT ⟨y n, mem_closedBall_zero_iff.mpr (hy_norm n), rfl⟩
  have hψc := hψy.cauchySeq
  rw [Metric.cauchySeq_iff'] at hψc
  obtain ⟨N, hN⟩ := hψc (‖μ‖ / 2) (by positivity)
  have hlt : ‖T (y (ψ (N + 1))) - T (y (ψ N))‖ < ‖μ‖ / 2 := by
    rw [← dist_eq_norm]
    exact hN (N + 1) (Nat.le_succ N)
  exact hlt.not_ge (hpair (hψ.injective.ne (Nat.succ_ne_self N)))

private lemma not_surjective_sub {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    {μ : ℂ} (hμ : μ ≠ 0) (hev : Module.End.HasEigenvalue T.toLinearMap μ) :
    ¬ Function.Surjective (μ • (1 : H →L[ℂ] H) - T) := by
  intro hsurj
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hev.exists_hasEigenvector
  let S : H →L[ℂ] H := μ • (1 : H →L[ℂ] H) - T
  have hSv₀ : S v₀ = 0 := by
    rw [Module.End.mem_genEigenspace_one] at hv₀_mem
    have h1 : T v₀ = μ • v₀ := hv₀_mem
    simp [S, h1]
  let x : ℕ → H := Nat.rec v₀ (fun _ prev => Classical.choose (hsurj prev))
  have hx0 : x 0 = v₀ := rfl
  have hx_step : ∀ n, S (x (n + 1)) = x n := fun n => Classical.choose_spec (hsurj (x n))
  have hx_pow_eq : ∀ n, (S.toLinearMap ^ n) (x n) = v₀ := fun n => by
    induction n with
    | zero => simp [hx0]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply]
      change (S.toLinearMap ^ n) (S (x (n + 1))) = v₀
      rw [hx_step n, ih]
  have hx_pow_zero : ∀ n, (S.toLinearMap ^ (n + 1)) (x n) = 0 := fun n => by
    rw [pow_succ', Module.End.mul_apply, hx_pow_eq n]
    exact hSv₀
  let K : ℕ → Submodule ℂ H := fun n => LinearMap.ker (S.toLinearMap ^ (n + 1))
  have hK_closed : ∀ n, IsClosed ((K n : Set H)) := fun n => by
    have hcont : Continuous ((S ^ (n + 1) : H →L[ℂ] H)) := ContinuousLinearMap.continuous _
    have hker : (K n : Set H) = (S ^ (n + 1) : H →L[ℂ] H) ⁻¹' {0} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, K, LinearMap.mem_ker,
        ← ContinuousLinearMap.toLinearMap_pow]
      rfl
    rw [hker]
    exact isClosed_singleton.preimage hcont
  have hK_mono : ∀ {m n}, m ≤ n → K m ≤ K n := fun hmn z hz => by
    simp only [K, LinearMap.mem_ker] at hz ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [add_right_comm, add_comm _ k, pow_add, Module.End.mul_apply, hz, map_zero]
  have hx_mem : ∀ n, x n ∈ K n := fun n => hx_pow_zero n
  have hx_not : ∀ n, x (n + 1) ∉ K n := fun n hmem => by
    have h1 : (S.toLinearMap ^ (n + 1)) (x (n + 1)) = 0 := hmem
    rw [hx_pow_eq (n + 1)] at h1
    exact hv₀_ne h1
  have hy_ex : ∀ n, ∃ y ∈ K (n + 1), ‖y‖ ≤ 3 ∧ ∀ w ∈ K n, 1 ≤ ‖y - w‖ := fun n => by
    have h1 : IsClosed (((K n).comap (K (n + 1)).subtype : Submodule ℂ (K (n + 1))) : Set (K (n + 1))) :=
      (hK_closed n).preimage continuous_subtype_val
    have h2 : ∃ z : K (n + 1), z ∉ (K n).comap (K (n + 1)).subtype :=
      ⟨⟨x (n + 1), hx_mem (n + 1)⟩, hx_not n⟩
    obtain ⟨⟨y, hyK⟩, hy_norm, hy_dist⟩ :=
      riesz_lemma_of_norm_lt (c := (2 : ℂ)) (by norm_num) (R := 3) (by norm_num) h1 h2
    refine ⟨y, hyK, hy_norm, fun w hw => ?_⟩
    exact hy_dist ⟨w, hK_mono (Nat.le_succ n) hw⟩ hw
  choose y hy_mem hy_norm hy_dist using hy_ex
  have hSy_mem : ∀ n, S (y n) ∈ K n := fun n => by
    have h := hy_mem n
    simp only [K, LinearMap.mem_ker] at h ⊢
    change ((S.toLinearMap ^ (n + 1)) * S.toLinearMap) (y n) = 0
    rw [← pow_succ]
    exact h
  have hTy_mem : ∀ n, T (y n) ∈ K (n + 1) := fun n => by
    have h1 : μ • y n ∈ K (n + 1) := Submodule.smul_mem _ _ (hy_mem n)
    have h2 : S (y n) ∈ K (n + 1) := hK_mono (Nat.le_succ n) (hSy_mem n)
    have heq : T (y n) = μ • y n - S (y n) := by simp [S]
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  have hpair : Pairwise fun m n => ‖μ‖ ≤ ‖T (y m) - T (y n)‖ := by
    have hsym : Std.Symm fun m n => ‖μ‖ ≤ ‖T (y m) - T (y n)‖ := by
      refine ⟨fun m n h => ?_⟩
      simpa [norm_sub_rev] using h
    refine Pairwise.of_lt fun m n hmn => ?_
    have hTy_m : T (y m) ∈ K n := hK_mono hmn (hTy_mem m)
    let w : H := μ⁻¹ • (S (y n) + T (y m))
    have hw_mem : w ∈ K n := Submodule.smul_mem _ _ (Submodule.add_mem _ (hSy_mem n) hTy_m)
    have hdiff : μ • (y n - w) = T (y n) - T (y m) := by
      simp only [w, smul_sub, smul_inv_smul₀ hμ, S]
      simp
      abel
    rw [norm_sub_rev, ← hdiff, norm_smul]
    calc ‖μ‖ = ‖μ‖ * 1 := (mul_one _).symm
      _ ≤ ‖μ‖ * ‖y n - w‖ := mul_le_mul_of_nonneg_left (hy_dist n w hw_mem) (norm_nonneg μ)
  obtain ⟨K', hK', hKT⟩ := hT.image_closedBall_subset_compact 3
  obtain ⟨y₀, _, ψ, hψ, hψy⟩ := hK'.tendsto_subseq fun n => hKT ⟨y n, by simpa using hy_norm n, rfl⟩
  have hψc := hψy.cauchySeq
  rw [Metric.cauchySeq_iff'] at hψc
  obtain ⟨N, hN⟩ := hψc ‖μ‖ (norm_pos_iff.mpr hμ)
  have hlt : ‖T (y (ψ (N + 1))) - T (y (ψ N))‖ < ‖μ‖ := by
    simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N)
  exact hlt.not_ge (hpair (hψ.injective.ne (Nat.succ_ne_self N)))

private lemma exists_eigenvalue_near {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    {μ : ℂ} (hμ : μ ≠ 0) (hev : Module.End.HasEigenvalue T.toLinearMap μ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ z : ℂ,
      Module.End.HasEigenvalue (sectionOp T n).toLinearMap z ∧ dist z μ ≤ ε := by
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hr₀_res⟩ := isolated_in_spectrum hT hμ
  intro ε hε
  let r : ℝ := min r₀ ε
  have hr_pos : 0 < r := lt_min hr₀_pos hε
  have hr_lt : r < ‖μ‖ := lt_of_le_of_lt (min_le_left _ _) hr₀_lt
  have hsphere_res : Metric.sphere μ r ⊆ resolventSet ℂ T := by
    intro z hz
    refine hr₀_res ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      exact (Metric.sphere_subset_closedBall hz).trans (min_le_left _ _)
    · intro hzm
      rw [Metric.mem_sphere, hzm, dist_self] at hz
      linarith
  have hcont_res : ContinuousOn (resolvent T) (Metric.sphere μ r) := by
    intro z hz
    exact (spectrum.hasDerivAt_resolvent_const_left (hsphere_res hz)).continuousAt.continuousWithinAt
  have hne_sph : (Metric.sphere μ r).Nonempty := ⟨μ + (r : ℂ), by simp [abs_of_pos hr_pos]⟩
  obtain ⟨zM, hzM_mem, hzM_max⟩ :=
    (isCompact_sphere μ r).exists_isMaxOn hne_sph hcont_res.norm
  let M : ℝ := max 1 ‖resolvent T zM‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bound : ∀ z ∈ Metric.sphere μ r, ‖resolvent T z‖ ≤ M := fun z hz =>
    (hzM_max hz).trans (le_max_right _ _)
  let S : H →L[ℂ] H := μ • (1 : H →L[ℂ] H) - T
  have hS_closed : IsClosed ((S.range : Submodule ℂ H) : Set H) := isClosed_range_sub hT hμ
  have hS_not_surj : ¬ Function.Surjective S := not_surjective_sub hT hμ hev
  rw [Function.Surjective, not_forall] at hS_not_surj
  obtain ⟨v, hv_not⟩ := hS_not_surj
  have hv_not_mem : v ∉ (S.range : Set H) := fun ⟨u, hu⟩ => hv_not ⟨u, hu⟩
  have hS_ne : (S.range : Set H).Nonempty := ⟨0, 0, map_zero S⟩
  let δ : ℝ := Metric.infDist v (S.range : Set H)
  have hδ_pos : 0 < δ := (hS_closed.notMem_iff_infDist_pos hS_ne).mp hv_not_mem
  let η : ℝ := min ((2 * M)⁻¹) (δ / (2 * M * ‖v‖ + 1))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hev_small : ∀ᶠ n in atTop, ‖sectionOp T n - T‖ < η := by
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp (tendsto_sectionOp hT)) η hη_pos
  refine hev_small.mono fun n hn => ?_
  let Tn := sectionOp T n
  have hTn_lt_inv : ‖Tn - T‖ < (2 * M)⁻¹ := lt_of_lt_of_le hn (min_le_left _ _)
  have hTn_lt_del : ‖Tn - T‖ * (2 * M * ‖v‖) < δ := by
    have h1 : ‖Tn - T‖ < δ / (2 * M * ‖v‖ + 1) := lt_of_lt_of_le hn (min_le_right _ _)
    have hden : 0 < 2 * M * ‖v‖ + 1 := by positivity
    have h2 : ‖Tn - T‖ * (2 * M * ‖v‖ + 1) < δ := (lt_div_iff₀ hden).mp h1
    nlinarith [norm_nonneg (Tn - T), hM_pos, norm_nonneg v]
  by_contra! hno
  have hball_res : Metric.closedBall μ r ⊆ resolventSet ℂ Tn := by
    intro z hz
    have hz_ne0 : z ≠ 0 := fun hz0 => by
      rw [Metric.mem_closedBall, hz0, dist_zero_left] at hz
      linarith
    by_contra hspec
    have hev_z : Module.End.HasEigenvalue Tn.toLinearMap z :=
      ((isCompactOperator_sectionOp hT n).hasEigenvalue_iff_mem_spectrum hz_ne0).mpr hspec
    exact (hno z hev_z).not_ge (le_trans (Metric.mem_closedBall.mp hz) (min_le_right _ _))
  have hsphere_bound : ∀ z ∈ Metric.sphere μ r, ‖(resolvent Tn z) v‖ ≤ 2 * M * ‖v‖ := by
    intro z hz
    have hz_resT : z ∈ resolventSet ℂ T := hsphere_res hz
    have hz_resTn : z ∈ resolventSet ℂ Tn := hball_res (Metric.sphere_subset_closedBall hz)
    let a : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - T
    let b : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - Tn
    have ha_unit : IsUnit a := spectrum.mem_resolventSet_iff.mp hz_resT
    have hb_unit : IsUnit b := spectrum.mem_resolventSet_iff.mp hz_resTn
    let u : H := (resolvent Tn z) v
    have hbu : b u = v := by
      have hmul : b * resolvent Tn z = 1 := Ring.mul_inverse_cancel b hb_unit
      have hcomp := congrArg (fun f : H →L[ℂ] H => f v) hmul
      simpa [ContinuousLinearMap.mul_def, u] using hcomp
    have hau : ‖u‖ ≤ M * ‖a u‖ := by
      have hmul : resolvent T z * a = 1 := Ring.inverse_mul_cancel a ha_unit
      have hu_eq : u = (resolvent T z) (a u) := by
        have hcomp := congrArg (fun f : H →L[ℂ] H => f u) hmul
        simpa [ContinuousLinearMap.mul_def] using hcomp.symm
      calc ‖u‖ = ‖(resolvent T z) (a u)‖ := by rw [← hu_eq]
        _ ≤ ‖resolvent T z‖ * ‖a u‖ := (resolvent T z).le_opNorm _
        _ ≤ M * ‖a u‖ := by gcongr; exact hM_bound z hz
    have hba : a u - b u = (Tn - T) u := by
      simp [a, b, sub_eq_add_neg]
      abel
    have hnorm_au : ‖a u‖ ≤ ‖v‖ + ‖Tn - T‖ * ‖u‖ := by
      calc ‖a u‖ = ‖b u + (Tn - T) u‖ := by rw [← hba]; simp
        _ ≤ ‖b u‖ + ‖(Tn - T) u‖ := norm_add_le _ _
        _ ≤ ‖v‖ + ‖Tn - T‖ * ‖u‖ := by rw [hbu]; gcongr; exact (Tn - T).le_opNorm u
    have hstep1 : ‖u‖ ≤ M * ‖v‖ + M * ‖Tn - T‖ * ‖u‖ := by
      calc ‖u‖ ≤ M * ‖a u‖ := hau
        _ ≤ M * (‖v‖ + ‖Tn - T‖ * ‖u‖) := by gcongr
        _ = M * ‖v‖ + M * ‖Tn - T‖ * ‖u‖ := by ring
    have hhalf : M * ‖Tn - T‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hTn_lt_inv.le hM_pos.le).trans_eq (by field_simp)
    have hstep2 : ‖u‖ ≤ M * ‖v‖ + (1 / 2) * ‖u‖ := by
      calc ‖u‖ ≤ M * ‖v‖ + M * ‖Tn - T‖ * ‖u‖ := hstep1
        _ ≤ M * ‖v‖ + (1 / 2) * ‖u‖ := by gcongr
    linarith
  let f : ℂ → H := fun z => (resolvent Tn z) v
  have hf_diffAt : ∀ z ∈ Metric.closedBall μ r, DifferentiableAt ℂ f z := fun z hz => by
    have hd : DifferentiableAt ℂ (resolvent Tn) z :=
      (spectrum.hasDerivAt_resolvent_const_left (hball_res hz)).differentiableAt
    exact (ContinuousLinearMap.apply ℂ H v).differentiableAt.comp z hd
  have hf_diff : DiffContOnCl ℂ f (Metric.ball μ r) :=
    ⟨fun z hz => (hf_diffAt z (Metric.ball_subset_closedBall hz)).differentiableWithinAt,
     fun z hz => (hf_diffAt z (Metric.closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  have hf_frontier : ∀ z ∈ frontier (Metric.ball μ r), ‖f z‖ ≤ 2 * M * ‖v‖ := fun z hz =>
    hsphere_bound z (Metric.frontier_ball_subset_sphere hz)
  have hf_μ : ‖f μ‖ ≤ 2 * M * ‖v‖ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf_diff hf_frontier
      (subset_closure (Metric.mem_ball_self hr_pos))
  let u : H := f μ
  have hbμ_unit : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - Tn) :=
    spectrum.mem_resolventSet_iff.mp (hball_res (Metric.mem_closedBall_self hr_pos.le))
  have hbμ_u : (μ • (1 : H →L[ℂ] H) - Tn) u = v := by
    have hmul : (algebraMap ℂ (H →L[ℂ] H) μ - Tn) * resolvent Tn μ = 1 :=
      Ring.mul_inverse_cancel _ hbμ_unit
    have hcomp := congrArg (fun g : H →L[ℂ] H => g v) hmul
    simpa [ContinuousLinearMap.mul_def, Algebra.algebraMap_eq_smul_one, u, f] using hcomp
  have hSu_dist : dist v (S u) < δ := by
    rw [dist_eq_norm]
    have heq : v - S u = (T - Tn) u := by
      rw [← hbμ_u]
      simp [S, sub_eq_add_neg]
      abel
    rw [heq, ← neg_sub Tn T, neg_apply, norm_neg]
    calc ‖(Tn - T) u‖ ≤ ‖Tn - T‖ * ‖u‖ := (Tn - T).le_opNorm u
      _ ≤ ‖Tn - T‖ * (2 * M * ‖v‖) := by gcongr
      _ < δ := hTn_lt_del
  exact hSu_dist.not_ge (Metric.infDist_le_dist_of_mem ⟨u, rfl⟩)

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324669.main := by
  intro T hT μ hμ
  by_cases hμ0 : μ = 0
  · subst hμ0
    exact ⟨fun _ => 0, fun n => hasEigenvalue_sectionOp_zero T n, tendsto_const_nhds⟩
  · have hspec_ev : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℂ,
        Module.End.HasEigenvalue (sectionOp T n).toLinearMap z ∧ dist z μ ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hev := exists_eigenvalue_near hT hμ0 hμ (1 / ((k : ℝ) + 1)) (by positivity)
      exact eventually_atTop.mp hev
    classical
    let good (n k : ℕ) : Prop := k ≤ n ∧ ∃ z : ℂ,
      Module.End.HasEigenvalue (sectionOp T n).toLinearMap z ∧ dist z μ ≤ 1 / ((k : ℝ) + 1)
    let S (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter (good n)
    let ν : ℕ → ℂ := fun n =>
      if h : (S n).Nonempty then
        Classical.choose ((Finset.mem_filter.mp (Finset.max'_mem (S n) h)).2.2)
      else 0
    refine ⟨ν, fun n => ?_, ?_⟩
    · dsimp only [ν]
      split_ifs with h
      · exact (Classical.choose_spec ((Finset.mem_filter.mp (Finset.max'_mem (S n) h)).2.2)).1
      · exact hasEigenvalue_sectionOp_zero T n
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hspec_ev K
      rw [eventually_atTop]
      refine ⟨max K N, fun n hn => ?_⟩
      have hKn : K ≤ n := le_trans (le_max_left K N) hn
      have hNn : N ≤ n := le_trans (le_max_right K N) hn
      have hK_mem : K ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hKn), hKn, hN n hNn⟩
      have hSne : (S n).Nonempty := ⟨K, hK_mem⟩
      have hle_max : K ≤ (S n).max' hSne := Finset.le_max' (S n) K hK_mem
      have hdist : dist (ν n) μ ≤ 1 / (((S n).max' hSne : ℝ) + 1) := by
        simp only [ν, dif_pos hSne]
        exact (Classical.choose_spec ((Finset.mem_filter.mp (Finset.max'_mem (S n) hSne)).2.2)).2
      have hden : ((K : ℝ) + 1) ≤ ((S n).max' hSne : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hle_max
      have hdiv : 1 / (((S n).max' hSne : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hden
      exact lt_of_le_of_lt (hdist.trans hdiv) hK
