import OMAStatements.S_mo_88868

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace OMA.P

open OMA.S_mo_88868

lemma nucCompact {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} (qz : IsNuclearOperator T) : IsCompactOperator T := by
  obtain ⟨u, w, q2o, q1o⟩ := qz
  let R : ℕ → H →L[ℝ] H := fun n => (innerSL ℝ (u n)).smulRight (w n)
  have qj : ∀ n, ‖R n‖ ≤ ‖u n‖ * ‖w n‖ := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    simp only [R, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs]
    calc |⟪u n, x⟫_ℝ| * ‖w n‖
        ≤ (‖u n‖ * ‖x‖) * ‖w n‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖u n‖ * ‖w n‖ * ‖x‖ := by ring
  have qk : Summable R := .of_norm_bounded q2o qj
  have qi : ∑' n, R n = T := by
    ext x
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp qk.hasSum.tendsto_sum_nat
      (ε / 2 / (‖x‖ + 1)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (q1o x).tendsto_sum_nat (ε / 2) (by positivity)
    set N := max N₁ N₂
    have q1 : ‖(∑ n ∈ Finset.range N, R n) x - (∑' n, R n) x‖ ≤ ε / 2 := by
      rw [← sub_apply]
      calc ‖(∑ n ∈ Finset.range N, R n - ∑' n, R n) x‖
          ≤ ‖∑ n ∈ Finset.range N, R n - ∑' n, R n‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ε / 2 / (‖x‖ + 1)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (by simpa [dist_eq_norm] using (hN₁ N (le_max_left _ _)).le) (norm_nonneg _)
        _ ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg x]
    have q2 : ‖(∑ n ∈ Finset.range N, R n) x - T x‖ < ε / 2 := by
      have q3 := hN₂ N (le_max_right _ _)
      rw [dist_eq_norm] at q3
      simpa only [FunLike.coe_sum, Finset.sum_apply, R, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply] using q3
    rw [dist_eq_norm]
    calc ‖(∑' n, R n) x - T x‖
        = ‖((∑' n, R n) x - (∑ n ∈ Finset.range N, R n) x) +
            ((∑ n ∈ Finset.range N, R n) x - T x)‖ := by abel_nf
      _ ≤ ‖(∑' n, R n) x - (∑ n ∈ Finset.range N, R n) x‖ +
            ‖(∑ n ∈ Finset.range N, R n) x - T x‖ := norm_add_le _ _
      _ = ‖(∑ n ∈ Finset.range N, R n) x - (∑' n, R n) x‖ +
            ‖(∑ n ∈ Finset.range N, R n) x - T x‖ := by rw [norm_sub_rev]
      _ ≤ ε / 2 + ε / 2 := add_le_add q1 q2.le
      _ = ε := by ring
  have q17 : Tendsto (fun N => ∑ n ∈ Finset.range N, R n) atTop (𝓝 T) := by
    rw [← qi]
    exact qk.hasSum.tendsto_sum_nat
  refine isCompactOperator_of_tendsto q17 (Eventually.of_forall fun N => ?_)
  have q0c : ∀ n, IsCompactOperator (R n) := fun n => by
    let V : Submodule ℝ H := ℝ ∙ w n
    have : FiniteDimensional ℝ V :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton (w n))
    have : LocallyCompactSpace V := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
    let f : H →L[ℝ] V := (R n).codRestrict V
      (fun x => Submodule.mem_span_singleton.mpr ⟨⟪u n, x⟫_ℝ, rfl⟩)
    have q1m : IsCompactOperator f := isCompactOperator_of_locallyCompactSpace_dom f
    exact q1m.clm_comp V.subtypeL
  induction N with
  | zero => simpa using isCompactOperator_zero
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (q0c N)

lemma measApplyMatrix {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H)
    (T : α → (H →L[ℝ] H))
    (x2 : ∀ i j, Measurable (fun a => ⟪e i, T a (e j)⟫_ℝ))
    (x3 : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric)
    (x : H) : Measurable (fun a => T a x) := by
  have xs : ∀ i, Measurable (fun a => ⟪e i, T a x⟫_ℝ) := fun i => by
    have q08 : ∀ a, Tendsto
        (fun N => ∑ j ∈ Finset.range N, ⟪e i, T a (e j)⟫_ℝ * ⟪e j, x⟫_ℝ)
        atTop (𝓝 ⟪e i, T a x⟫_ℝ) := fun a => by
      have q2m := (e.hasSum_inner_mul_inner (T a (e i)) x).tendsto_sum_nat
      rw [← (x3 a).apply_clm (e i) x]
      refine q2m.congr (fun N => Finset.sum_congr rfl fun j _ => ?_)
      rw [(x3 a).apply_clm (e i) (e j)]
    refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr q08)
    exact Finset.measurable_sum _ fun j _ => (x2 i j).mul_const _
  have q08 : ∀ a, Tendsto
      (fun N => ∑ i ∈ Finset.range N, ⟪e i, T a x⟫_ℝ • e i)
      atTop (𝓝 (T a x)) := fun a => by
    have q2m := (e.hasSum_repr (T a x)).tendsto_sum_nat
    refine q2m.congr (fun N => Finset.sum_congr rfl fun i _ => ?_)
    rw [e.repr_apply_apply]
  refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr q08)
  exact Finset.measurable_sum _ fun i _ => (xs i).smul_const (e i)

lemma measApply {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H)
    (T : α → (H →L[ℝ] H))
    (x1 : ∀ x : H, Measurable (fun a => T a x))
    {x : α → H} (q31 : Measurable x) :
    Measurable (fun a => T a (x a)) := by
  have q08 : ∀ a, Tendsto
      (fun N => ∑ j ∈ Finset.range N, ⟪e j, x a⟫_ℝ • T a (e j))
      atTop (𝓝 (T a (x a))) := fun a => by
    have q2m := ((e.hasSum_repr (x a)).mapL (T a)).tendsto_sum_nat
    refine q2m.congr (fun N => Finset.sum_congr rfl fun j _ => ?_)
    rw [e.repr_apply_apply, map_smul]
  refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr q08)
  exact Finset.measurable_sum _ fun j _ =>
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp q31).smul
      (x1 (e j))

lemma measOpNorm {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (T : α → (H →L[ℝ] H))
    (x1 : ∀ x : H, Measurable (fun a => T a x))
    (x3 : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric) :
    Measurable (fun a => ‖T a‖) := by
  let d : ℕ → H := TopologicalSpace.denseSeq H
  have q1j : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  have xx : ∀ a, ‖T a‖ =
      (⨆ n : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d n)|).toReal := fun a => by
    have xo : ⨆ n : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d n)| ≤ ENNReal.ofReal ‖T a‖ :=
      iSup_le fun n => ENNReal.ofReal_le_ofReal ((T a).rayleighQuotient_le_norm _)
    have q0e : (⨆ n : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d n)|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top xo
    symm
    refine le_antisymm ?_ ?_
    · exact (ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) xo)
    · by_cases x4 : T a = 0
      · simp [x4]
      have q16 : ‖T a‖ = ⨆ x, |(T a).rayleighQuotient x| :=
        (T a).norm_eq_iSup_rayleighQuotient (x3 a)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have q2a : max 0 (‖T a‖ - ε) < ‖T a‖ := max_lt (norm_pos_iff.mpr x4) (by linarith)
      conv_rhs at q2a => rw [q16]
      obtain ⟨x, q31⟩ := (lt_ciSup_iff (T a).bddAbove_rayleighQuotient).mp q2a
      have q32 : x ≠ 0 := by
        rintro rfl
        simp only [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero] at q31
        exact (le_max_left 0 _).not_gt q31
      let U : Set H := {y : H | y ≠ 0 ∧ max 0 (‖T a‖ - ε) < |(T a).rayleighQuotient y|}
      have xd : IsOpen U := by
        have xr : ContinuousOn (fun y => |(T a).rayleighQuotient y|) {0}ᶜ := by
          intro y q3a
          refine ContinuousWithinAt.abs ?_
          refine ContinuousWithinAt.div ?_ ?_ (by simpa using q3a)
          · exact (T a).reApplyInnerSelf_continuous.continuousWithinAt
          · exact (continuous_norm.pow 2).continuousWithinAt
        have q0k := xr.isOpen_inter_preimage isOpen_compl_singleton
          (isOpen_Ioi (a := max 0 (‖T a‖ - ε)))
        convert q0k using 1
        ext y
        simp [U]
      have xc : U.Nonempty := ⟨x, q32, q31⟩
      obtain ⟨n, q2c⟩ := q1j.exists_mem_open xd xc
      have q2d : ENNReal.ofReal (max 0 (‖T a‖ - ε)) ≤
          ⨆ k : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d k)| :=
        le_iSup_of_le n (ENNReal.ofReal_le_ofReal q2c.2.le)
      have q2e : max 0 (‖T a‖ - ε) ≤
          (⨆ k : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d k)|).toReal := by
        calc max 0 (‖T a‖ - ε)
            = (ENNReal.ofReal (max 0 (‖T a‖ - ε))).toReal :=
              (ENNReal.toReal_ofReal (le_max_left _ _)).symm
          _ ≤ (⨆ k : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d k)|).toReal :=
              ENNReal.toReal_mono q0e q2d
      linarith [le_max_right 0 (‖T a‖ - ε)]
  have q0b : Measurable (fun a => ⨆ n : ℕ, ENNReal.ofReal |(T a).rayleighQuotient (d n)|) := by
    refine Measurable.iSup fun n => ?_
    refine ENNReal.measurable_ofReal.comp (Measurable.abs ?_)
    have q02 : Measurable (fun a => ⟪T a (d n), d n⟫_ℝ) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp (x1 (d n))
    exact q02.div_const (‖d n‖ ^ 2)
  simpa only [funext xx] using q0b.ennreal_toReal

private lemma eigNorm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H}
    (x5 : IsCompactOperator T) (x9 : (T : H →ₗ[ℝ] H).IsSymmetric)
    (x7 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (x6 : T ≠ 0) :
    Module.End.HasEigenvalue (T : Module.End ℝ H) ‖T‖ := by
  have q8 : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact x6 (Subsingleton.elim _ _)
  have q2f : ∀ x : H, 0 ≤ T.rayleighQuotient x := fun x => by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, x9.apply_clm]
    exact div_nonneg (x7 x) (sq_nonneg _)
  by_contra q0j
  have q0u : algebraMap ℝ ℝ ‖T‖ ∈ resolventSet ℝ T := by
    by_contra q0c
    exact q0j ((x5.hasEigenvalue_iff_mem_spectrum (norm_ne_zero_iff.mpr x6)).mpr q0c)
  obtain ⟨ε, hε0, hε⟩ := T.rayleighQuotient_le_of_norm_mem_resolventSet q0u
  have xl : ∀ x, |T.rayleighQuotient x| ≤ ‖T‖ - ε := fun x => by
    rw [abs_of_nonneg (q2f x)]
    exact hε x
  have q16 : ‖T‖ ≤ ‖T‖ - ε := by
    calc ‖T‖ = ⨆ x, |T.rayleighQuotient x| := T.norm_eq_iSup_rayleighQuotient x9
      _ ≤ ‖T‖ - ε := ciSup_le xl
  linarith

open Classical in
noncomputable def prOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (x : H) : H :=
  if T = 0 then 0 else
    let V : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) ‖T‖
    have xi : (V : Set H) = (T - ‖T‖ • ContinuousLinearMap.id ℝ H) ⁻¹' {0} := by
      ext y
      simp [V, sub_eq_zero]
    have xe : IsClosed (V : Set H) := by
      rw [xi]
      exact isClosed_singleton.preimage (T - ‖T‖ • ContinuousLinearMap.id ℝ H).continuous
    haveI : CompleteSpace V := xe.completeSpace_coe
    V.starProjection x

private lemma powSuccZero {r c : ℝ} (q2k : 0 ≤ r) (q2l : r < 1) :
    Tendsto (fun n : ℕ => r ^ (n + 1) * c) atTop (𝓝 0) := by
  have q2i : Tendsto (fun n : ℕ => r ^ (n + 1) * c) atTop (𝓝 (0 * c)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one q2k q2l).comp (tendsto_add_atTop_nat 1)).mul_const c
  rwa [zero_mul] at q2i

lemma powTopProj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H}
    (x5 : IsCompactOperator T) (x9 : (T : H →ₗ[ℝ] H).IsSymmetric)
    (x7 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (x : H) :
    Tendsto (fun n : ℕ => ((‖T‖⁻¹ • T) ^ (n + 1)) x) atTop (𝓝 (prOp T x)) := by
  by_cases x0 : T = 0
  · simp [prOp, x0]
  simp only [prOp, if_neg x0]
  set μ : ℝ := ‖T‖
  have hμ : 0 < μ := norm_pos_iff.mpr x0
  set V : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) μ
  have : FiniteDimensional ℝ V :=
    ContinuousLinearMap.finite_dimensional_eigenspace x5 μ hμ.ne'
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : V.HasOrthogonalProjection := inferInstance
  set S : H →L[ℝ] H := μ⁻¹ • T
  have qt : IsCompactOperator S := x5.smul μ⁻¹
  have qv : (S : H →ₗ[ℝ] H).IsSymmetric := fun a b => by
    change ⟪μ⁻¹ • T a, b⟫_ℝ = ⟪a, μ⁻¹ • T b⟫_ℝ
    simp [inner_smul_left, inner_smul_right, x9.apply_clm]
  have qu : ∀ y, 0 ≤ ⟪y, S y⟫_ℝ := fun y => by
    change 0 ≤ ⟪y, μ⁻¹ • T y⟫_ℝ
    rw [inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr hμ.le) (x7 y)
  have qs : ‖S‖ = 1 := by
    simp only [S, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr hμ)]
    exact inv_mul_cancel₀ hμ.ne'
  have xf : ∀ v ∈ Vᗮ, S v ∈ Vᗮ := fun v q2u => by
    have q1 := x9.invariant_orthogonalComplement_eigenspace μ v q2u
    exact Vᗮ.smul_mem μ⁻¹ q1
  set S' : Vᗮ →L[ℝ] Vᗮ := S.restrict xf
  have qo : IsCompactOperator S' := qt.restrict' xf
  have qr : (S' : Vᗮ →ₗ[ℝ] Vᗮ).IsSymmetric := qv.restrict_invariant xf
  have qq : ∀ y : Vᗮ, 0 ≤ ⟪y, S' y⟫_ℝ := fun y => qu (y : H)
  have qm : ‖S'‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    change ‖S (y : H)‖ ≤ 1 * ‖(y : H)‖
    calc ‖S (y : H)‖ ≤ ‖S‖ * ‖(y : H)‖ := S.le_opNorm (y : H)
      _ = 1 * ‖(y : H)‖ := by rw [qs]
  have qn : ‖S'‖ < 1 := by
    refine lt_of_le_of_ne qm fun xx => ?_
    have qp : S' ≠ 0 := by
      intro q0
      rw [q0, ContinuousLinearMap.opNorm_zero] at xx
      exact zero_ne_one xx
    have q1k := eigNorm qo qr qq qp
    rw [xx] at q1k
    obtain ⟨z, q3d, q3e⟩ := q1k.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, one_smul] at q3d
    have q3c : (z : H) ∈ V := by
      rw [Module.End.mem_eigenspace_iff]
      have qy : S (z : H) = (z : H) := congrArg Subtype.val q3d
      have xb : T (z : H) = μ • (z : H) := by
        calc T (z : H) = μ • (μ⁻¹ • T (z : H)) := by rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
          _ = μ • S (z : H) := rfl
          _ = μ • (z : H) := by rw [qy]
      exact xb
    have q3f : (z : H) ∈ Vᗮ := z.2
    have q3b : (z : H) = 0 := Submodule.disjoint_def.mp (Submodule.isOrtho_orthogonal_right V).disjoint _ q3c q3f
    exact q3e (Subtype.ext q3b)
  let u : H := V.starProjection x
  let w : H := x - u
  have q2s : u ∈ V := V.starProjection_apply_mem x
  have q30 : w ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
  have qw : ∀ n : ℕ, (S ^ n) u = u := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change S ((S ^ n) u) = u
      rw [ih]
      have xa : T u = μ • u := Module.End.mem_eigenspace_iff.mp q2s
      change μ⁻¹ • T u = u
      rw [xa, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  have qx : ∀ n : ℕ, (S ^ n) w = ((S' ^ n) ⟨w, q30⟩ : H) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change S ((S ^ n) w) = (S' ((S' ^ n) ⟨w, q30⟩) : H)
      rw [ih]
      rfl
  have xt : ∀ n : ℕ, (S ^ (n + 1)) x = u + ((S' ^ (n + 1)) ⟨w, q30⟩ : H) := fun n => by
    have q38 : x = u + w := by simp [w]
    conv_lhs => rw [q38, map_add, qw (n + 1), qx (n + 1)]
  have q0s : ∀ n : ℕ, ‖S' ^ (n + 1)‖ ≤ ‖S'‖ ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le (S' ^ (n + 1)) S').trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have q1a : Tendsto (fun n : ℕ => ((S' ^ (n + 1)) ⟨w, q30⟩ : H)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => ‖S'‖ ^ (n + 1) * ‖w‖)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · change ‖(S' ^ (n + 1)) ⟨w, q30⟩‖ ≤ ‖S'‖ ^ (n + 1) * ‖w‖
      calc ‖(S' ^ (n + 1)) ⟨w, q30⟩‖
          ≤ ‖S' ^ (n + 1)‖ * ‖(⟨w, q30⟩ : Vᗮ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖S'‖ ^ (n + 1) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (q0s n) (norm_nonneg _)
    · exact powSuccZero (norm_nonneg S') qn
  have q0u : Tendsto (fun n : ℕ => u + ((S' ^ (n + 1)) ⟨w, q30⟩ : H)) atTop (𝓝 (u + 0)) :=
    tendsto_const_nhds.add q1a
  rw [add_zero] at q0u
  exact q0u.congr (fun n => (xt n).symm)

private lemma topProjExists {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (x5 : IsCompactOperator T) (x9 : (T : H →ₗ[ℝ] H).IsSymmetric)
    (x7 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (x6 : T ≠ 0) :
    ∃ i : ℕ, prOp T (e i) ≠ 0 := by
  have q1k := eigNorm x5 x9 x7 x6
  obtain ⟨z, q3d, q3e⟩ := q1k.exists_hasEigenvector
  set V : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) ‖T‖
  have hμ : 0 < ‖T‖ := norm_pos_iff.mpr x6
  have : FiniteDimensional ℝ V :=
    ContinuousLinearMap.finite_dimensional_eigenspace x5 ‖T‖ hμ.ne'
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : V.HasOrthogonalProjection := inferInstance
  by_contra xm
  push Not at xm
  have q02 : ∀ i : ℕ, ⟪e i, z⟫_ℝ = 0 := fun i => by
    have q1 : V.starProjection (e i) = 0 := by
      have q1p := xm i
      simpa only [prOp, if_neg x6] using q1p
    have q0l : e i ∈ Vᗮ := by
      simpa [q1] using V.sub_starProjection_mem_orthogonal (e i)
    exact (Submodule.mem_orthogonal' V (e i)).mp q0l z q3d
  have q3b : z = 0 := by
    have q2m := e.hasSum_repr z
    have q3g : (fun i => e.repr z i • e i) = 0 := by
      ext i
      rw [e.repr_apply_apply, q02 i, zero_smul, Pi.zero_apply]
    rw [q3g] at q2m
    exact (q2m.unique hasSum_zero)
  exact q3e q3b

open Classical in
noncomputable def vTop {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (T : H →L[ℝ] H) : H :=
  if h : ∃ i : ℕ, prOp T (e i) ≠ 0 then
    let i := Nat.find h
    ‖prOp T (e i)‖⁻¹ • prOp T (e i)
  else e 0

private lemma topVecSpec {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (x5 : IsCompactOperator T) (x9 : (T : H →ₗ[ℝ] H).IsSymmetric)
    (x7 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (x6 : T ≠ 0) :
    ‖vTop e T‖ = 1 ∧ T (vTop e T) = ‖T‖ • vTop e T := by
  classical
  have q1l := topProjExists e x5 x9 x7 x6
  have q2n := Nat.find_spec q1l
  set i := Nat.find q1l
  have xx : vTop e T = ‖prOp T (e i)‖⁻¹ • prOp T (e i) := by
    simp [vTop, dif_pos q1l, i]
  have q0h : ‖vTop e T‖ = 1 := by
    rw [xx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr q2n)]
  have hμ : 0 < ‖T‖ := norm_pos_iff.mpr x6
  set V : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) ‖T‖
  have : FiniteDimensional ℝ V :=
    ContinuousLinearMap.finite_dimensional_eigenspace x5 ‖T‖ hμ.ne'
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  haveI : V.HasOrthogonalProjection := inferInstance
  have q00 : prOp T (e i) ∈ V := by
    simp only [prOp, if_neg x6]
    exact V.starProjection_apply_mem (e i)
  have xw : T (prOp T (e i)) = ‖T‖ • prOp T (e i) :=
    Module.End.mem_eigenspace_iff.mp q00
  have xv : T (vTop e T) = ‖T‖ • vTop e T := by
    rw [xx, map_smul, xw, smul_comm]
  exact ⟨q0h, xv⟩

lemma measTopProj {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H)
    (T : α → (H →L[ℝ] H))
    (x1 : ∀ x : H, Measurable (fun a => T a x))
    (x5 : ∀ a, IsCompactOperator (T a))
    (x9 : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric)
    (x7 : ∀ a x, 0 ≤ ⟪x, T a x⟫_ℝ)
    (x : H) : Measurable (fun a => prOp (T a) x) := by
  have q0h : Measurable (fun a => ‖T a‖) := measOpNorm T x1 x9
  have q0r : ∀ n : ℕ, Measurable (fun a => ((‖T a‖⁻¹ • T a) ^ n) x) := fun n => by
    induction n with
    | zero =>
      simp only [pow_zero, one_apply_eq_self]
      exact measurable_const
    | succ n ih =>
      have q0f : (fun a => ((‖T a‖⁻¹ • T a) ^ (n + 1)) x) =
          fun a => ‖T a‖⁻¹ • T a (((‖T a‖⁻¹ • T a) ^ n) x) := by
        ext a
        rw [pow_succ']
        rfl
      rw [q0f]
      exact (q0h.inv).smul (measApply e T x1 ih)
  refine measurable_of_tendsto_metrizable (fun n => q0r (n + 1)) (tendsto_pi_nhds.mpr fun a => ?_)
  exact powTopProj (x5 a) (x9 a) (x7 a) x

lemma measTopVec {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H)
    (T : α → (H →L[ℝ] H))
    (x1 : ∀ x : H, Measurable (fun a => T a x))
    (x5 : ∀ a, IsCompactOperator (T a))
    (x9 : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric)
    (x7 : ∀ a x, 0 ≤ ⟪x, T a x⟫_ℝ) :
    Measurable (fun a => vTop e (T a)) := by
  classical
  let w : ℕ → α → H := fun i a => prOp (T a) (e i)
  have q30 : ∀ i, Measurable (w i) := fun i =>
    measTopProj e T x1 x5 x9 x7 (e i)
  let u : ℕ → α → H := fun i a => ‖w i a‖⁻¹ • w i a
  have q2s : ∀ i, Measurable (u i) := fun i => (q30 i).norm.inv.smul (q30 i)
  let A : ℕ → Set α := fun i => {a | w i a ≠ 0 ∧ ∀ j < i, w j a = 0}
  have q4 : ∀ i, MeasurableSet (A i) := fun i => by
    have q1 : MeasurableSet {a | w i a ≠ 0} := (q30 i (measurableSet_singleton 0)).compl
    have q2 : MeasurableSet {a | ∀ j < i, w j a = 0} := by
      have : {a | ∀ j < i, w j a = 0} = ⋂ j ∈ Finset.range i, {a | w j a = 0} := by
        ext a; simp [Finset.mem_range]
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ => q30 j (measurableSet_singleton 0)
    exact q1.inter q2
  intro s q2m
  have q0t : (fun a => vTop e (T a)) ⁻¹' s =
      (⋃ i : ℕ, A i ∩ (u i ⁻¹' s)) ∪ ((⋃ i : ℕ, A i)ᶜ ∩ {a | e 0 ∈ s}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases q1l : ∃ i : ℕ, w i a ≠ 0
    · have q0v : a ∈ A (Nat.find q1l) :=
        ⟨Nat.find_spec q1l, fun j q1s => not_not.mp (Nat.find_min q1l q1s)⟩
      constructor
      · intro q1f
        left
        refine ⟨Nat.find q1l, q0v, ?_⟩
        simpa [vTop, dif_pos q1l, u, w] using q1f
      · rintro (⟨i, q1p, q2t⟩ | ⟨q2g, _⟩)
        · have q1q : i = Nat.find q1l := by
            refine le_antisymm ?_ (Nat.find_le q1p.1)
            by_contra q2a
            push Not at q2a
            exact Nat.find_spec q1l (q1p.2 (Nat.find q1l) q2a)
          subst q1q
          simpa [vTop, dif_pos q1l, u, w] using q2t
        · exact absurd ⟨Nat.find q1l, q0v⟩ q2g
    · have q2g : ¬ ∃ i, a ∈ A i := by
        rintro ⟨i, q1p⟩
        exact q1l ⟨i, q1p.1⟩
      have q1b : vTop e (T a) = e 0 := by
        unfold vTop
        rw [dif_neg q1l]
      constructor
      · intro q1f
        right
        exact ⟨q2g, q1b ▸ q1f⟩
      · rintro (⟨i, q1p, _⟩ | ⟨_, q1f⟩)
        · exact absurd ⟨i, q1p⟩ q2g
        · rwa [q1b]
  rw [q0t]
  refine (MeasurableSet.iUnion fun i => (q4 i).inter (q2s i q2m)).union ?_
  refine (MeasurableSet.iUnion q4).compl.inter ?_
  by_cases q0 : e 0 ∈ s
  · simp [q0]
  · simp [q0]

noncomputable def stOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (T : H →L[ℝ] H) : H →L[ℝ] H :=
  T - ‖T‖ • ((innerSL ℝ (vTop e T)).smulRight (vTop e T))

noncomputable def sqOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (T : H →L[ℝ] H) : ℕ → (H →L[ℝ] H)
  | 0 => T
  | k + 1 => stOp e (sqOp e T k)

lemma stProps {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (x5 : IsCompactOperator T) (x9 : (T : H →ₗ[ℝ] H).IsSymmetric)
    (x7 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) :
    IsCompactOperator (stOp e T) ∧
    ((stOp e T : H →ₗ[ℝ] H).IsSymmetric) ∧
    (∀ x, 0 ≤ ⟪x, stOp e T x⟫_ℝ) ∧
    (‖stOp e T‖ ≤ ‖T‖) := by
  by_cases x0 : T = 0
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [stOp, x0] using isCompactOperator_zero
    · intro x y; simp [stOp, x0]
    · intro x; simp [stOp, x0]
    · simp [stOp, x0]
  obtain ⟨q2x, q2w⟩ := topVecSpec e x5 x9 x7 x0
  set v := vTop e T
  set R : H →L[ℝ] H := ‖T‖ • ((innerSL ℝ v).smulRight v)
  have ql : IsCompactOperator R := by
    let V : Submodule ℝ H := ℝ ∙ v
    haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v)
    haveI : LocallyCompactSpace V := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
    let f : H →L[ℝ] V := R.codRestrict V (fun x => by
      refine Submodule.mem_span_singleton.mpr ⟨‖T‖ * ⟪v, x⟫_ℝ, ?_⟩
      simp [R, ContinuousLinearMap.smulRight_apply, smul_smul])
    exact (isCompactOperator_of_locallyCompactSpace_dom f).clm_comp V.subtypeL
  have q0x : IsCompactOperator (stOp e T) := x5.sub ql
  have q11 : (stOp e T : H →ₗ[ℝ] H).IsSymmetric := fun x y => by
    change ⟪stOp e T x, y⟫_ℝ = ⟪x, stOp e T y⟫_ℝ
    simp only [stOp, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [x9.apply_clm x y, real_inner_comm v x, real_inner_comm y v]
    ring
  have q0y : ∀ x : H, ⟪x, stOp e T x⟫_ℝ = ⟪x - ⟪v, x⟫_ℝ • v, T (x - ⟪v, x⟫_ℝ • v)⟫_ℝ := fun x => by
    set c : ℝ := ⟪v, x⟫_ℝ
    set y : H := x - c • v
    have q39 : x = y + c • v := by simp [y]
    have q05 : ⟪y, v⟫_ℝ = 0 := by
      simp [y, inner_sub_left, inner_smul_left, c, q2x, real_inner_comm]
    have q04 : ⟪y, T v⟫_ℝ = 0 := by
      rw [q2w, inner_smul_right, q05, mul_zero]
    have q03 : ⟪v, T y⟫_ℝ = 0 := by
      rw [← x9.apply_clm, real_inner_comm, q04]
    have xk : ⟪x, T x⟫_ℝ = ⟪y, T y⟫_ℝ + c ^ 2 * ‖T‖ := by
      rw [q39, map_add, map_smul]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        q2w, real_inner_self_eq_norm_sq, q2x, RCLike.conj_to_real]
      rw [q05, q03]
      ring
    have xj : ⟪x, R x⟫_ℝ = c ^ 2 * ‖T‖ := by
      simp [R, ContinuousLinearMap.smulRight_apply, inner_smul_right, real_inner_comm x v, c]
      ring
    change ⟪x, T x - R x⟫_ℝ = ⟪y, T y⟫_ℝ
    rw [inner_sub_right, xk, xj]
    ring
  have q10 : ∀ x, 0 ≤ ⟪x, stOp e T x⟫_ℝ := fun x => by
    rw [q0y x]
    exact x7 _
  have q0z : ‖stOp e T‖ ≤ ‖T‖ := by
    rw [(stOp e T).norm_eq_iSup_rayleighQuotient q11]
    refine ciSup_le fun x => ?_
    by_cases q31 : x = 0
    · simp [q31]
    have q0g : 0 ≤ (stOp e T).rayleighQuotient x := by
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real, q11.apply_clm]
      exact div_nonneg (q10 x) (sq_nonneg _)
    rw [abs_of_nonneg q0g, ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, q11.apply_clm,
      q0y x]
    set y := x - ⟪v, x⟫_ℝ • v
    have q0i : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have q1e : ⟪y, v⟫_ℝ = 0 := by
        simp [y, inner_sub_left, inner_smul_left, q2x, real_inner_comm]
      have q36 : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖⟪v, x⟫_ℝ • v‖ ^ 2 := by
        have q39 : x = y + ⟪v, x⟫_ℝ • v := by simp [y]
        conv_lhs => rw [q39]
        rw [norm_add_sq_real, inner_smul_right, q1e, mul_zero, mul_zero, add_zero]
      linarith [sq_nonneg ‖⟪v, x⟫_ℝ • v‖]
    have q1d : ⟪y, T y⟫_ℝ ≤ ‖T‖ * ‖y‖ ^ 2 := by
      calc ⟪y, T y⟫_ℝ ≤ ‖y‖ * ‖T y‖ := real_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _)
        _ = ‖T‖ * ‖y‖ ^ 2 := by ring
    calc ⟪y, T y⟫_ℝ / ‖x‖ ^ 2
        ≤ (‖T‖ * ‖y‖ ^ 2) / ‖x‖ ^ 2 := div_le_div_of_nonneg_right q1d (sq_nonneg _)
      _ ≤ (‖T‖ * ‖x‖ ^ 2) / ‖x‖ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q0i (norm_nonneg _)) (sq_nonneg _)
      _ = ‖T‖ := by field_simp [q31]
  exact ⟨q0x, q11, q10, q0z⟩

lemma sqProps {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (x5 : IsCompactOperator T) (x9 : (T : H →ₗ[ℝ] H).IsSymmetric)
    (x7 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (k : ℕ) :
    IsCompactOperator (sqOp e T k) ∧
    ((sqOp e T k : H →ₗ[ℝ] H).IsSymmetric) ∧
    (∀ x, 0 ≤ ⟪x, sqOp e T k x⟫_ℝ) := by
  induction k with
  | zero => exact ⟨x5, x9, x7⟩
  | succ k ih =>
    have h := stProps e ih.1 ih.2.1 ih.2.2
    exact ⟨h.1, h.2.1, h.2.2.1⟩

lemma sqMeas {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : HilbertBasis ℕ ℝ H) (T : α → (H →L[ℝ] H))
    (x1 : ∀ x : H, Measurable (fun a => T a x))
    (x5 : ∀ a, IsCompactOperator (T a))
    (x9 : ∀ a, (T a : H →ₗ[ℝ] H).IsSymmetric)
    (x7 : ∀ a x, 0 ≤ ⟪x, T a x⟫_ℝ) (k : ℕ) :
    ∀ x : H, Measurable (fun a => sqOp e (T a) k x) := by
  induction k with
  | zero => exact x1
  | succ k ih =>
    intro x
    have q1x : ∀ a, IsCompactOperator (sqOp e (T a) k) := fun a =>
      (sqProps e (x5 a) (x9 a) (x7 a) k).1
    have q25 : ∀ a, (sqOp e (T a) k : H →ₗ[ℝ] H).IsSymmetric := fun a =>
      (sqProps e (x5 a) (x9 a) (x7 a) k).2.1
    have q23 : ∀ a y, 0 ≤ ⟪y, sqOp e (T a) k y⟫_ℝ := fun a =>
      (sqProps e (x5 a) (x9 a) (x7 a) k).2.2
    have q0h := measOpNorm (fun a => sqOp e (T a) k) ih q25
    have q1c := measTopVec e (fun a => sqOp e (T a) k) ih q1x q25 q23
    have q02 : Measurable (fun a => ⟪vTop e (sqOp e (T a) k), x⟫_ℝ) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp q1c
    have xx : (fun a => sqOp e (T a) (k + 1) x) =
        fun a => sqOp e (T a) k x - (‖sqOp e (T a) k‖ * ⟪vTop e (sqOp e (T a) k), x⟫_ℝ) •
          vTop e (sqOp e (T a) k) := by
      ext a
      simp [sqOp, stOp, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
    rw [xx]
    exact (ih x).sub ((q0h.mul q02).smul q1c)

private lemma notFinite {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) : ¬ FiniteDimensional ℝ H := by
  intro q1n
  have q29 : LinearIndependent ℝ e := e.orthonormal.linearIndependent
  haveI : Finite ℕ := q29.finite
  exact not_finite ℕ

lemma sqEigen {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    (x5 : IsCompactOperator T) (x9 : (T : H →ₗ[ℝ] H).IsSymmetric)
    (x8 : ∀ x : H, x ≠ 0 → 0 < ⟪x, T x⟫_ℝ) :
    let ev : ℕ → ℝ := fun k => ‖sqOp e T k‖
    let vec : ℕ → H := fun k => vTop e (sqOp e T k)
    Orthonormal ℝ vec ∧
    (Submodule.span ℝ (Set.range vec)).topologicalClosure = ⊤ ∧
    (∀ k, T (vec k) = ev k • vec k) := by
  have x7 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ := fun x => by
    by_cases q31 : x = 0
    · simp [q31]
    · exact (x8 x q31).le
  let ev : ℕ → ℝ := fun k => ‖sqOp e T k‖
  let vec : ℕ → H := fun k => vTop e (sqOp e T k)
  have q06 : ∀ k : ℕ,
      sqOp e T k ≠ 0 ∧
      ‖vec k‖ = 1 ∧
      (∀ j < k, sqOp e T k (vec j) = 0) ∧
      (∀ j < k, ⟪vec j, vec k⟫_ℝ = 0) ∧
      (∀ x, (∀ j < k, ⟪vec j, x⟫_ℝ = 0) → sqOp e T k x = T x) := by
    intro k
    induction k with
    | zero =>
      have x6 : T ≠ 0 := by
        intro q0
        have := x8 (e 0) (e.orthonormal.ne_zero 0)
        simp [q0] at this
      have q24 := sqProps e x5 x9 x7 0
      have q2v := topVecSpec e q24.1 q24.2.1 q24.2.2 x6
      exact ⟨x6, q2v.1, fun j q1s => by omega, fun j q1s => by omega, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨q21, q2z, q27, q22, q20⟩ := ih
      have q24 := sqProps e x5 x9 x7 k
      have q1z := (topVecSpec e q24.1 q24.2.1 q24.2.2 q21).2
      have q15 : ∀ j < k + 1, sqOp e T (k + 1) (vec j) = 0 := fun j q1s => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp q1s with q2a | rfl
        · have q0n : ⟪vec k, vec j⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact q22 j q2a
          simp only [sqOp, stOp, sub_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          rw [q27 j q2a, q0n, zero_smul, smul_zero, sub_zero]
        · simp only [sqOp, stOp, sub_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          rw [q1z, real_inner_self_eq_norm_sq, q2z, one_pow, one_smul, sub_self]
      have q12 : ∀ x, (∀ j < k + 1, ⟪vec j, x⟫_ℝ = 0) → sqOp e T (k + 1) x = T x :=
        fun x q31 => by
          have q34 : ∀ j < k, ⟪vec j, x⟫_ℝ = 0 := fun j q1s => q31 j (Nat.lt_succ_of_lt q1s)
          have q37 : ⟪vec k, x⟫_ℝ = 0 := q31 k (Nat.lt_succ_self k)
          simp only [sqOp, stOp, sub_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          rw [q20 x q34, q37, zero_smul, smul_zero, sub_zero]
      have q13 : sqOp e T (k + 1) ≠ 0 := by
        let V : Submodule ℝ H := Submodule.span ℝ (Set.range (fun j : Fin (k + 1) => vec j))
        have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
        have xg : V ≠ ⊤ := by
          intro q2q
          apply notFinite e
          have q2r : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := q2q ▸ this
          exact (Submodule.topEquiv : (⊤ : Submodule ℝ H) ≃ₗ[ℝ] H).finiteDimensional
        have xh : Vᗮ ≠ ⊥ := by
          intro q1g
          have q1h : (⊥ : Submodule ℝ H)ᗮ = ⊤ :=
            eq_top_iff.mpr fun z _ => (Submodule.mem_orthogonal' _ z).mpr fun w q30 => by
              rw [Submodule.mem_bot] at q30
              simp [q30]
          have q1i : V.topologicalClosure = ⊤ := by
            rw [← Submodule.orthogonal_orthogonal_eq_closure, q1g, q1h]
          rw [V.closed_of_finiteDimensional.submodule_topologicalClosure_eq] at q1i
          exact xg q1i
        obtain ⟨x, q33, q32⟩ := Submodule.exists_mem_ne_zero_of_ne_bot xh
        have q35 : ∀ j < k + 1, ⟪vec j, x⟫_ℝ = 0 := fun j q1s => by
          have q1t : vec j ∈ V := Submodule.subset_span ⟨⟨j, q1s⟩, rfl⟩
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal' V x).mp q33 (vec j) q1t
        have q0p : 0 < ⟪x, sqOp e T (k + 1) x⟫_ℝ := by
          rw [q12 x q35]
          exact x8 x q32
        intro q0
        simp [q0] at q0p
      have q1w := sqProps e x5 x9 x7 (k + 1)
      have q2y := topVecSpec e q1w.1 q1w.2.1 q1w.2.2 q13
      have q14 : ∀ j < k + 1, ⟪vec j, vec (k + 1)⟫_ℝ = 0 := fun j q1s => by
        have q1 : ⟪vec j, sqOp e T (k + 1) (vec (k + 1))⟫_ℝ = 0 := by
          rw [← q1w.2.1.apply_clm, q15 j q1s, inner_zero_left]
        rw [q2y.2, inner_smul_right] at q1
        exact (mul_eq_zero.mp q1).resolve_left (norm_ne_zero_iff.mpr q13)
      exact ⟨q13, q2y.1, q15, q14, q12⟩
  have q0o : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases lt_trichotomy i j with q1r | rfl | q1u
    · simp only [q1r.ne, ↓reduceIte]
      exact (q06 j).2.2.2.1 i q1r
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq, (q06 i).2.1, one_pow]
    · simp only [q1u.ne', ↓reduceIte]
      rw [real_inner_comm]
      exact (q06 i).2.2.2.1 j q1u
  have xv : ∀ k, T (vec k) = ev k • vec k := fun k => by
    have q24 := sqProps e x5 x9 x7 k
    have q1z := (topVecSpec e q24.1 q24.2.1 q24.2.2 (q06 k).1).2
    have q20 := (q06 k).2.2.2.2 (vec k) (fun j q1s => (q06 k).2.2.2.1 j q1s)
    rw [← q20, q1z]
  have xn : Antitone ev := antitone_nat_of_succ_le fun k => by
    have q24 := sqProps e x5 x9 x7 k
    exact (stProps e q24.1 q24.2.1 q24.2.2).2.2.2
  have q18 : Tendsto ev atTop (𝓝 0) := by
    by_contra q0j
    have q0q : ∀ k, 0 ≤ ev k := fun k => norm_nonneg _
    have xo : ∃ δ > 0, ∀ k, δ ≤ ev k := by
      have q01 : 0 < ⨅ k, ev k := by
        by_contra q28
        push Not at q28
        have q0 : ⨅ k, ev k = 0 := le_antisymm q28 (le_ciInf q0q)
        have q2p : Tendsto ev atTop (𝓝 (⨅ k, ev k)) :=
          tendsto_atTop_ciInf xn ⟨0, fun _ ⟨k, q1v⟩ => q1v ▸ q0q k⟩
        rw [q0] at q2p
        exact q0j q2p
      exact ⟨⨅ k, ev k, q01, fun k => ciInf_le ⟨0, fun _ ⟨m, q2b⟩ => q2b ▸ q0q m⟩ k⟩
    obtain ⟨δ, hδ0, hδ⟩ := xo
    obtain ⟨K, q5, q6⟩ := x5.image_closedBall_subset_compact 1
    have xz : ∀ k, T (vec k) ∈ K := fun k =>
      q6 ⟨vec k, by simp [(q06 k).2.1], rfl⟩
    obtain ⟨y, -, φ, hφ, hφ_lim⟩ := q5.tendsto_subseq xz
    have xq : CauchySeq (fun n => T (vec (φ n))) := hφ_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at xq
    obtain ⟨N, q7⟩ := xq δ hδ0
    have q0d : φ N ≠ φ (N + 1) := hφ.injective.ne (Nat.lt_succ_self N).ne
    have xu := q7 N le_rfl (N + 1) (Nat.le_succ N)
    rw [dist_eq_norm, xv (φ N), xv (φ (N + 1))] at xu
    have q0w : ‖ev (φ N) • vec (φ N) - ev (φ (N + 1)) • vec (φ (N + 1))‖ ^ 2 =
        ev (φ N) ^ 2 + ev (φ (N + 1)) ^ 2 := by
      have q2h := orthonormal_iff_ite.mp q0o (φ N) (φ (N + 1))
      simp only [q0d, ↓reduceIte] at q2h
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        (q06 (φ N)).2.1, (q06 (φ (N + 1))).2.1, mul_one, mul_one,
        inner_smul_left, inner_smul_right, q2h, mul_zero, mul_zero, mul_zero, sub_zero,
        sq_abs, sq_abs]
    have xy : 2 * δ ^ 2 ≤ ‖ev (φ N) • vec (φ N) - ev (φ (N + 1)) • vec (φ (N + 1))‖ ^ 2 := by
      rw [q0w]
      nlinarith [hδ (φ N), hδ (φ (N + 1))]
    have q0a : ‖ev (φ N) • vec (φ N) - ev (φ (N + 1)) • vec (φ (N + 1))‖ ^ 2 < δ ^ 2 := by
      nlinarith [norm_nonneg (ev (φ N) • vec (φ N) - ev (φ (N + 1)) • vec (φ (N + 1))), xu]
    nlinarith [sq_nonneg δ]
  have q0m : (Submodule.span ℝ (Set.range vec))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x q31
    rw [Submodule.mem_bot]
    by_contra q32
    have q35 : ∀ k : ℕ, ⟪vec k, x⟫_ℝ = 0 := fun k => by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ x).mp q31 (vec k) (Submodule.subset_span ⟨k, rfl⟩)
    have q07 : ∀ k : ℕ, ⟪x, T x⟫_ℝ ≤ ev k * ‖x‖ ^ 2 := fun k => by
      have xx : sqOp e T k x = T x := (q06 k).2.2.2.2 x fun j _ => q35 j
      rw [← xx]
      calc ⟪x, sqOp e T k x⟫_ℝ ≤ ‖x‖ * ‖sqOp e T k x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (ev k * ‖x‖) := mul_le_mul_of_nonneg_left ((sqOp e T k).le_opNorm x) (norm_nonneg _)
        _ = ev k * ‖x‖ ^ 2 := by ring
    have q09 : ⟪x, T x⟫_ℝ ≤ 0 := by
      have q19 : Tendsto (fun k => ev k * ‖x‖ ^ 2) atTop (𝓝 (0 * ‖x‖ ^ 2)) :=
        q18.mul_const _
      rw [zero_mul] at q19
      exact ge_of_tendsto q19 (Eventually.of_forall q07)
    exact (x8 x q32).not_ge q09
  have xp : (⊥ : Submodule ℝ H)ᗮ = ⊤ :=
    eq_top_iff.mpr fun z _ => (Submodule.mem_orthogonal' _ z).mpr fun w q30 => by
      rw [Submodule.mem_bot] at q30
      simp [q30]
  exact ⟨q0o,
    by rw [← Submodule.orthogonal_orthogonal_eq_closure, q0m, xp],
    xv⟩

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_mo_88868.main := by
  intro Ω ι H mΩ _ _ 𝓕 _ _ _ _ e q q2j Q qe qg qh qf
  let α := ι × Ω
  letI : MeasurableSpace α := 𝓕.predictable
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  let Q' : α → (H →L[ℝ] H) := Function.uncurry Q
  have qb : ∀ i j, Measurable (fun a : α => ⟪e i, Q' a (e j)⟫_ℝ) := fun i j => by
    have h := (q2j i j).measurable
    convert h using 1
    ext ⟨t, ω⟩
    exact qe t ω i j
  have qd : ∀ a : α, (Q' a : H →ₗ[ℝ] H).IsSymmetric := fun ⟨t, ω⟩ => qh t ω
  have q9 : ∀ a : α, IsCompactOperator (Q' a) := fun ⟨t, ω⟩ =>
    nucCompact (qf t ω)
  have qc : ∀ a : α, ∀ x : H, 0 ≤ ⟪x, Q' a x⟫_ℝ := fun ⟨t, ω⟩ x => by
    by_cases q31 : x = 0
    · simp [q31]
    · exact (qg t ω x q31).le
  have qa : ∀ x : H, Measurable (fun a : α => Q' a x) :=
    measApplyMatrix e Q' qb qd
  let ev : ℕ → ι → Ω → ℝ := fun k t ω => ‖sqOp e (Q t ω) k‖
  let vec : ℕ → ι → Ω → H := fun k t ω => vTop e (sqOp e (Q t ω) k)
  refine ⟨ev, vec, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have q1y := sqMeas e Q' qa q9 qd qc k
    have q26 : ∀ a : α, (sqOp e (Q' a) k : H →ₗ[ℝ] H).IsSymmetric := fun a =>
      (sqProps e (q9 a) (qd a) (qc a) k).2.1
    exact (measOpNorm _ q1y q26).stronglyMeasurable
  · intro k
    have q1y := sqMeas e Q' qa q9 qd qc k
    have q1x : ∀ a : α, IsCompactOperator (sqOp e (Q' a) k) := fun a =>
      (sqProps e (q9 a) (qd a) (qc a) k).1
    have q25 : ∀ a : α, (sqOp e (Q' a) k : H →ₗ[ℝ] H).IsSymmetric := fun a =>
      (sqProps e (q9 a) (qd a) (qc a) k).2.1
    have q23 : ∀ a : α, ∀ x, 0 ≤ ⟪x, sqOp e (Q' a) k x⟫_ℝ := fun a =>
      (sqProps e (q9 a) (qd a) (qc a) k).2.2
    exact (measTopVec e _ q1y q1x q25 q23).stronglyMeasurable
  · intro t ω
    exact (sqEigen e (q9 ⟨t, ω⟩) (qd ⟨t, ω⟩) (qg t ω)).1
  · intro t ω
    exact (sqEigen e (q9 ⟨t, ω⟩) (qd ⟨t, ω⟩) (qg t ω)).2.1
  · intro t ω k
    exact (sqEigen e (q9 ⟨t, ω⟩) (qd ⟨t, ω⟩) (qg t ω)).2.2 k
