import OMAStatements.S_mo_472066

/-!
# Disproof of smooth compactness for negatively curved conformal metrics on the disk

We disprove `OMA.S_mo_472066.main` using the explicit sequence of conformal metrics
`q n x = (4 / (1 - ‖x‖²)²) * exp (cos ((n + 1) * x₀) / (10 * (n + 1)²))`
on the unit disk, taking curvature bounds `m = 1 / 2` and `M = 2`.
Every `q n` is smooth, positive, and complete with curvature in `[-2, -1/2]`.
Yet `q n → qBase` uniformly on `disk`, forcing any local `C^∞` subsequential
limit `q₀` to agree with `qBase` near `0`, whereas `∂²(q n)/∂x₀²(0) → 78 / 5 ≠ 16`.
-/

open OMA.S_mo_472066 Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology

namespace OMA.P_mo_472066

private noncomputable def proj0 : Plane →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0

private noncomputable def e0 : Plane :=
  EuclideanSpace.single 0 (1 : ℝ)

private lemma proj0_eq_inner (v : Plane) : proj0 v = inner ℝ v e0 := by
  change v.ofLp 0 = inner ℝ v (EuclideanSpace.single 0 (1 : ℝ))
  rw [EuclideanSpace.inner_single_right]
  simp

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma proj0_e0 : proj0 e0 = 1 := by
  rw [proj0_eq_inner, real_inner_self_eq_norm_sq, norm_e0]
  norm_num

private noncomputable def qBase (x : Plane) : ℝ :=
  4 / (1 - ‖x‖ ^ 2) ^ 2

private noncomputable def pert (n : ℕ) (x : Plane) : ℝ :=
  Real.cos (((n : ℝ) + 1) * proj0 x) / (10 * ((n : ℝ) + 1) ^ 2)

private noncomputable def q (n : ℕ) (x : Plane) : ℝ :=
  qBase x * Real.exp (pert n x)

private lemma one_sub_norm_sq_pos {x : Plane} (hx : x ∈ disk) : 0 < 1 - ‖x‖ ^ 2 := by
  rw [disk, mem_ball_zero_iff] at hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  linarith

private lemma qBase_ge_four {x : Plane} (hx : x ∈ disk) : 4 ≤ qBase x := by
  have hr : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos hx
  have hle : (1 - ‖x‖ ^ 2) ^ 2 ≤ 1 := by
    have h1 : 1 - ‖x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖x‖]
    nlinarith
  rw [qBase, le_div_iff₀ (sq_pos_of_pos hr)]
  nlinarith

private lemma abs_pert_le (n : ℕ) (x : Plane) : |pert n x| ≤ 1 / 10 := by
  rw [pert, abs_div]
  have hden : 10 ≤ |10 * ((n : ℝ) + 1) ^ 2| := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hpos : 0 < 10 * ((n : ℝ) + 1) ^ 2 := by positivity
    rw [abs_of_pos hpos]
    nlinarith
  have hcos : |Real.cos (((n : ℝ) + 1) * proj0 x)| ≤ 1 := Real.abs_cos_le_one _
  calc
    |Real.cos (((n : ℝ) + 1) * proj0 x)| / |10 * ((n : ℝ) + 1) ^ 2|
      ≤ 1 / |10 * ((n : ℝ) + 1) ^ 2| :=
        div_le_div_of_nonneg_right hcos (abs_nonneg _)
    _ ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hden

private lemma exp_pert_lower (n : ℕ) (x : Plane) : 9 / 10 ≤ Real.exp (pert n x) := by
  have h := (abs_le.mp (abs_pert_le n x)).1
  linarith [Real.add_one_le_exp (pert n x)]

private lemma exp_neg_pert_bounds (n : ℕ) (x : Plane) :
    9 / 10 ≤ Real.exp (-pert n x) ∧ Real.exp (-pert n x) ≤ 10 / 9 := by
  have h := abs_le.mp (abs_pert_le n x)
  have hl : 9 / 10 ≤ Real.exp (-pert n x) := by linarith [Real.add_one_le_exp (-pert n x)]
  have hu : Real.exp (-pert n x) ≤ 10 / 9 := by
    have h1 : 9 / 10 ≤ Real.exp (pert n x) := exp_pert_lower n x
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  exact ⟨hl, hu⟩

private lemma q_pos (n : ℕ) {x : Plane} (hx : x ∈ disk) : 0 < q n x := by
  have hq : 4 ≤ qBase x := qBase_ge_four hx
  have he : 0 < Real.exp (pert n x) := Real.exp_pos _
  unfold q
  positivity

private lemma contDiffOn_qBase (k : WithTop ℕ∞) : ContDiffOn ℝ k qBase disk := by
  unfold qBase
  refine ContDiffOn.div contDiffOn_const ?_ ?_
  · exact (contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).pow 2
  · intro x hx
    exact pow_ne_zero 2 (one_sub_norm_sq_pos hx).ne'

private lemma contDiff_pert (k : WithTop ℕ∞) (n : ℕ) : ContDiff ℝ k (pert n) := by
  unfold pert
  exact ((Real.contDiff_cos.comp (contDiff_const.mul proj0.contDiff)).div_const _)

private lemma contDiffOn_q (k : WithTop ℕ∞) (n : ℕ) : ContDiffOn ℝ k (q n) disk :=
  (contDiffOn_qBase k).mul (Real.contDiff_exp.comp (contDiff_pert k n)).contDiffOn

private lemma lengthSet_nonempty (n : ℕ) {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    {l : ℝ | ∃ γ : ℝ → Plane,
      ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) disk ∧ γ 0 = x ∧ γ 1 = y ∧
      l = ∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖}.Nonempty := by
  let γ : ℝ → Plane := fun t => (1 - t) • x + t • y
  have hγc : ContDiffOn ℝ 1 γ (Icc 0 1) :=
    (((contDiffOn_const.sub contDiffOn_id).smul contDiffOn_const).add
      (contDiffOn_id.smul contDiffOn_const)).of_le le_top
  have hγm : MapsTo γ (Icc 0 1) disk := fun t ht =>
    convex_ball (0 : Plane) 1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  exact ⟨_, γ, hγc, hγm, by simp [γ], by simp [γ], rfl⟩

private lemma lengthDistance_path_lower (n : ℕ) {x y : Plane}
    {γ : ℝ → Plane} (hγc : ContDiffOn ℝ 1 γ (Icc 0 1)) (hγm : MapsTo γ (Icc 0 1) disk)
    (hγ0 : γ 0 = x) (hγ1 : γ 1 = y) :
    ‖x - y‖ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖ ∧
      |(-(1 / 2 : ℝ) * Real.log (1 - ‖y‖ ^ 2)) - (-(1 / 2 : ℝ) * Real.log (1 - ‖x‖ ^ 2))| ≤
        ∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖ := by
  let γ' : ℝ → Plane := fun t => derivWithin γ (Icc 0 1) t
  have hsqrt1 : ∀ z ∈ disk, 1 ≤ Real.sqrt (q n z) := by
    intro z hz
    have hq4 := qBase_ge_four hz
    have he := exp_pert_lower n z
    have hq1 : 1 ≤ q n z := by
      unfold q
      nlinarith
    exact Real.one_le_sqrt.mpr hq1
  have hsqrt_inv : ∀ z ∈ disk, 1 / (1 - ‖z‖ ^ 2) ≤ Real.sqrt (q n z) := by
    intro z hz
    have hr := one_sub_norm_sq_pos hz
    have he := exp_pert_lower n z
    have hsq : (1 / (1 - ‖z‖ ^ 2)) ^ 2 ≤ q n z := by
      rw [div_pow, one_pow, q, qBase]
      have hpos : 0 < (1 - ‖z‖ ^ 2) ^ 2 := sq_pos_of_pos hr
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hcont_fderiv : ContinuousOn (fderivWithin ℝ γ (Icc 0 1)) (Icc 0 1) :=
    hγc.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hcont_deriv : ContinuousOn γ' (Icc 0 1) := by
    have hev : ContinuousOn (fun t => (fderivWithin ℝ γ (Icc 0 1) t) 1) (Icc 0 1) :=
      (ContinuousLinearMap.apply ℝ Plane (1 : ℝ)).continuous.comp_continuousOn hcont_fderiv
    refine hev.congr fun t _ => rfl
  have hint_deriv : IntervalIntegrable γ' MeasureTheory.volume 0 1 :=
    hcont_deriv.intervalIntegrable_of_Icc (by norm_num)
  have hint_norm : IntervalIntegrable (fun t => ‖γ' t‖) MeasureTheory.volume 0 1 :=
    hcont_deriv.norm.intervalIntegrable_of_Icc (by norm_num)
  have hcont_sqrt : ContinuousOn (fun t => Real.sqrt (q n (γ t))) (Icc 0 1) :=
    ((contDiffOn_q ∞ n).continuousOn.comp hγc.continuousOn hγm).sqrt
  have hint_len : IntervalIntegrable (fun t => Real.sqrt (q n (γ t)) * ‖γ' t‖)
      MeasureTheory.volume 0 1 :=
    (hcont_sqrt.mul hcont_deriv.norm).intervalIntegrable_of_Icc (by norm_num)
  have hhas_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ γ t :=
      ((hγc.differentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    have heq : γ' t = deriv γ t := derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    rw [heq]
    exact hdiff.hasDerivAt
  have hftc : ∫ t in (0 : ℝ)..1, γ' t = y - x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hγc.continuousOn
      hhas_deriv hint_deriv, hγ0, hγ1]
  have hnorm_le : ‖x - y‖ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖γ' t‖ := by
    calc
      ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
      _ = ‖∫ t in (0 : ℝ)..1, γ' t‖ := by rw [hftc]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ := intervalIntegral.norm_integral_le_integral_norm
        (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖γ' t‖ := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint_norm hint_len fun t ht => ?_
        exact le_mul_of_one_le_left (norm_nonneg _) (hsqrt1 (γ t) (hγm ht))
  let g : Plane → ℝ := fun z => -(1 / 2 : ℝ) * Real.log (1 - ‖z‖ ^ 2)
  have hg_cont : ContinuousOn (fun t => g (γ t)) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t => 1 - ‖γ t‖ ^ 2) (Icc 0 1) :=
      continuousOn_const.sub (hγc.continuousOn.norm.pow 2)
    refine continuousOn_const.mul (h1.log fun t ht => (one_sub_norm_sq_pos (hγm ht)).ne')
  let g' : ℝ → ℝ := fun t => inner ℝ (γ t) (γ' t) / (1 - ‖γ t‖ ^ 2)
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => g (γ s)) (g' t) t := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hr : 1 - ‖γ t‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos (hγm htIcc)).ne'
    have hnsq : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) t := by
      have hinner := HasDerivAt.inner ℝ (hhas_deriv t ht) (hhas_deriv t ht)
      have hnorm : (fun s => inner ℝ (γ s) (γ s)) = fun s => ‖γ s‖ ^ 2 := by
        ext s; exact real_inner_self_eq_norm_sq (γ s)
      rw [hnorm] at hinner
      refine hinner.congr_deriv ?_
      rw [real_inner_comm (γ' t) (γ t)]
      ring
    have hsub : HasDerivAt (fun s => 1 - ‖γ s‖ ^ 2) (-(2 * inner ℝ (γ t) (γ' t))) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub hnsq).congr_deriv (by ring)
    have hlog : HasDerivAt (fun s => Real.log (1 - ‖γ s‖ ^ 2))
        ((-(2 * inner ℝ (γ t) (γ' t))) / (1 - ‖γ t‖ ^ 2)) t :=
      hsub.log hr
    refine (hlog.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    dsimp [g']
    ring
  have hg'_cont : ContinuousOn g' (Icc 0 1) := by
    refine (hγc.continuousOn.inner hcont_deriv).div
      (continuousOn_const.sub (hγc.continuousOn.norm.pow 2)) fun t ht =>
      (one_sub_norm_sq_pos (hγm ht)).ne'
  have hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 1 :=
    hg'_cont.intervalIntegrable_of_Icc (by norm_num)
  have hftc_g : ∫ t in (0 : ℝ)..1, g' t = g y - g x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hg_cont
      hg_deriv hg'_int, hγ0, hγ1]
  have hg_le : |g y - g x| ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖γ' t‖ := by
    calc
      |g y - g x| = ‖∫ t in (0 : ℝ)..1, g' t‖ := by rw [hftc_g, Real.norm_eq_abs]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖g' t‖ := intervalIntegral.norm_integral_le_integral_norm
        (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖γ' t‖ := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hg'_cont.norm.intervalIntegrable_of_Icc (by norm_num)) hint_len fun t ht => ?_
        have hz := hγm ht
        have hrpos := one_sub_norm_sq_pos hz
        have hnorm1 : ‖γ t‖ ≤ 1 := by
          rw [disk, mem_ball_zero_iff] at hz
          exact hz.le
        have hcs : |inner ℝ (γ t) (γ' t)| ≤ ‖γ t‖ * ‖γ' t‖ := abs_real_inner_le_norm _ _
        have hbound : ‖g' t‖ ≤ (1 / (1 - ‖γ t‖ ^ 2)) * ‖γ' t‖ := by
          rw [Real.norm_eq_abs]
          dsimp [g']
          rw [abs_div, abs_of_pos hrpos, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right
            (hcs.trans ((mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)).trans_eq (one_mul _)))
            hrpos.le
        exact hbound.trans (mul_le_mul_of_nonneg_right (hsqrt_inv _ hz) (norm_nonneg _))
  exact ⟨hnorm_le, hg_le⟩

private lemma lengthDistance_bounds (n : ℕ) {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    ‖x - y‖ ≤ lengthDistance (q n) x y ∧
      |(-(1 / 2 : ℝ) * Real.log (1 - ‖y‖ ^ 2)) - (-(1 / 2 : ℝ) * Real.log (1 - ‖x‖ ^ 2))| ≤
        lengthDistance (q n) x y := by
  have hne := lengthSet_nonempty n hx hy
  refine ⟨le_csInf hne fun l hl => ?_, le_csInf hne fun l hl => ?_⟩
  · rcases hl with ⟨γ, hγc, hγm, hγ0, hγ1, rfl⟩
    exact (lengthDistance_path_lower n hγc hγm hγ0 hγ1).1
  · rcases hl with ⟨γ, hγc, hγm, hγ0, hγ1, rfl⟩
    exact (lengthDistance_path_lower n hγc hγm hγ0 hγ1).2

private lemma lengthDistance_tendsto_zero (n : ℕ) {x : Plane} (hx : x ∈ disk)
    {u : ℕ → Plane} (hu_disk : ∀ i, u i ∈ disk) (hu_lim : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => lengthDistance (q n) (u i) x) atTop (𝓝 0) := by
  have hx' : ‖x‖ < 1 := by simpa [disk, mem_ball_zero_iff] using hx
  let r : ℝ := (1 - ‖x‖) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub : closedBall x r ⊆ disk := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [disk, mem_ball_zero_iff]
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      calc
        ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    dsimp [r] at hy ⊢
    linarith
  have hcomp : IsCompact (closedBall x r) := isCompact_closedBall x r
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image ((contDiffOn_q ∞ n).continuousOn.mono hsub)
  have hev : ∀ᶠ i in atTop, dist (u i) x ≤ r := hu_lim (closedBall_mem_nhds x hr)
  have hdist_le : ∀ᶠ i in atTop,
      lengthDistance (q n) (u i) x ≤ Real.sqrt M * dist (u i) x := by
    filter_upwards [hev] with i hi
    let γ : ℝ → Plane := fun t => (1 - t) • u i + t • x
    have hγc : ContDiffOn ℝ 1 γ (Icc 0 1) :=
      (((contDiffOn_const.sub contDiffOn_id).smul contDiffOn_const).add
        (contDiffOn_id.smul contDiffOn_const)).of_le le_top
    have hγm : MapsTo γ (Icc 0 1) (closedBall x r) := by
      intro t ht
      refine (convex_closedBall x r) hi (mem_closedBall_self hr.le) (sub_nonneg.mpr ht.2) ht.1 ?_
      ring
    have hγm_disk : MapsTo γ (Icc 0 1) disk := fun t ht => hsub (hγm ht)
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t = x - u i := by
      intro t ht
      have hhas : HasDerivAt γ (x - u i) t := by
        have h1 : HasDerivAt (fun s => (1 - s) • u i) ((-1 : ℝ) • u i) t :=
          ((hasDerivAt_id t).const_sub 1).smul_const (u i)
        have h2 : HasDerivAt (fun s => s • x) ((1 : ℝ) • x) t :=
          (hasDerivAt_id t).smul_const x
        refine (h1.fun_add h2).congr_deriv ?_
        simp [sub_eq_add_neg, add_comm]
      exact hhas.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have hmem : (∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖) ∈
        {l : ℝ | ∃ γ : ℝ → Plane,
          ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) disk ∧ γ 0 = u i ∧ γ 1 = x ∧
          l = ∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖} :=
      ⟨γ, hγc, hγm_disk, by simp [γ], by simp [γ], rfl⟩
    have hle_int : (∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖) ≤
        Real.sqrt M * dist (u i) x := by
      have hcont_len : ContinuousOn (fun t => Real.sqrt (q n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖)
          (Icc 0 1) := by
        have h1 : ContinuousOn (fun t => Real.sqrt (q n (γ t))) (Icc 0 1) :=
          ((contDiffOn_q ∞ n).continuousOn.comp hγc.continuousOn hγm_disk).sqrt
        have h2 : ContinuousOn (fun t => ‖derivWithin γ (Icc 0 1) t‖) (Icc 0 1) := by
          refine (continuousOn_const : ContinuousOn (fun _ : ℝ => ‖x - u i‖) (Icc 0 1)).congr
            fun t ht => ?_
          rw [hderiv t ht]
        exact h1.mul h2
      calc
        (∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖)
          ≤ ∫ t in (0 : ℝ)..1, Real.sqrt M * ‖x - u i‖ := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hcont_len.intervalIntegrable_of_Icc (by norm_num))
              intervalIntegrable_const fun t ht => ?_
            rw [hderiv t ht]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact Real.sqrt_le_sqrt (hM ⟨γ t, hγm ht, rfl⟩)
        _ = Real.sqrt M * dist (u i) x := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul, dist_eq_norm, norm_sub_rev]
    have hbdd : BddBelow {l : ℝ | ∃ γ : ℝ → Plane,
        ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) disk ∧ γ 0 = u i ∧ γ 1 = x ∧
        l = ∫ t in (0 : ℝ)..1, Real.sqrt (q n (γ t)) * ‖derivWithin γ (Icc 0 1) t‖} := by
      refine ⟨0, fun l hl => ?_⟩
      rcases hl with ⟨γ', _, _, _, _, rfl⟩
      exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
    exact (csInf_le hbdd hmem).trans hle_int
  have hnonneg : ∀ i, 0 ≤ lengthDistance (q n) (u i) x := fun i =>
    le_csInf (lengthSet_nonempty n (hu_disk i) hx) fun l hl => by
      rcases hl with ⟨γ', _, _, _, _, rfl⟩
      exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
  have hlim_rhs : Tendsto (fun i => Real.sqrt M * dist (u i) x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hu_lim))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall hnonneg) hdist_le

private lemma completeOnDisk_q (n : ℕ) : completeOnDisk (q n) := by
  intro u hu_disk hu_cauchy
  have hcauchy_plane : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact (lengthDistance_bounds n (hu_disk i) (hu_disk j)).1.trans_lt (hN i hi j hj)
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_plane
  obtain ⟨N, hN⟩ := hu_cauchy 1 zero_lt_one
  let g : Plane → ℝ := fun z => -(1 / 2 : ℝ) * Real.log (1 - ‖z‖ ^ 2)
  have hg_ub : ∀ i ≥ N, g (u i) ≤ g (u N) + 1 := by
    intro i hi
    have hb := (lengthDistance_bounds n (hu_disk i) (hu_disk N)).2.trans_lt (hN i hi N le_rfl)
    dsimp [g] at hb ⊢
    linarith [abs_lt.mp hb]
  have hnorm_ub : ∀ i ≥ N, 1 - ‖u i‖ ^ 2 ≥ Real.exp (-2 * (g (u N) + 1)) := by
    intro i hi
    have hg1 : -2 * (g (u N) + 1) ≤ Real.log (1 - ‖u i‖ ^ 2) := by
      have := hg_ub i hi
      dsimp [g] at this ⊢
      linarith
    have hr := one_sub_norm_sq_pos (hu_disk i)
    have := Real.exp_le_exp.mpr hg1
    rwa [Real.exp_log hr] at this
  have hlim_sq : Tendsto (fun i => 1 - ‖u i‖ ^ 2) atTop (𝓝 (1 - ‖x‖ ^ 2)) :=
    tendsto_const_nhds.sub ((hx_lim.norm).pow 2)
  have hge_lim : Real.exp (-2 * (g (u N) + 1)) ≤ 1 - ‖x‖ ^ 2 :=
    ge_of_tendsto hlim_sq (eventually_atTop.mpr ⟨N, hnorm_ub⟩)
  have hx_pos : 0 < 1 - ‖x‖ ^ 2 := (Real.exp_pos _).trans_le hge_lim
  have hx_disk : x ∈ disk := by
    rw [disk, mem_ball_zero_iff]
    nlinarith [norm_nonneg x]
  exact ⟨x, hx_disk, lengthDistance_tendsto_zero n hx_disk hu_disk hx_lim⟩

private lemma smoothMetric_q (n : ℕ) : smoothMetric (q n) :=
  ⟨contDiffOn_q ∞ n, fun _ hx => q_pos n hx, completeOnDisk_q n⟩

private lemma iteratedFDeriv_two_diag {f : Plane → ℝ} {x v : Plane} (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 f x ![v, v] = deriv (deriv (fun t : ℝ => f (x + t • v))) 0 := by
  obtain ⟨f', ⟨u, hu, huf⟩, hf'⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hf
  have hev_line : ∀ᶠ t : ℝ in 𝓝 0,
      deriv (fun s : ℝ => f (x + s • v)) t = f' (x + t • v) v := by
    have hcont_line : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hcont_line.continuousAt.preimage_mem_nhds (by simpa using hu)] with t ht
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((huf (x + t • v) ht).comp_hasDerivAt t hline).deriv
  have hd_line : deriv (deriv (fun s : ℝ => f (x + s • v))) 0 = fderiv ℝ f' x v v := by
    rw [EventuallyEq.deriv_eq hev_line]
    let ev : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hcomp : HasFDerivAt (fun y => f' y v) (ev.comp (fderiv ℝ f' x)) x :=
      ev.hasFDerivAt.comp x (hf'.differentiableAt one_ne_zero).hasFDerivAt
    have hline0 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp0 : HasFDerivAt (fun y => f' y v) (ev.comp (fderiv ℝ f' x)) (x + (0 : ℝ) • v) := by
      simpa using hcomp
    have htot := (hcomp0.comp_hasDerivAt 0 hline0).deriv
    change deriv ((fun y => f' y v) ∘ fun s => x + s • v) 0 = fderiv ℝ f' x v v
    simpa [ev] using htot
  rw [hd_line, iteratedFDeriv_succ_apply_left]
  have hev_it1 : iteratedFDeriv ℝ 1 f =ᶠ[𝓝 x]
      fun y => (continuousMultilinearCurryFin1 ℝ Plane ℝ).symm (f' y) := by
    filter_upwards [hu] with y hy
    ext m
    rw [iteratedFDeriv_one_apply]
    simp [(huf y hy).fderiv]
  have hf1_eq : fderiv ℝ (iteratedFDeriv ℝ 1 f) x =
      (continuousMultilinearCurryFin1 ℝ Plane ℝ).symm.toContinuousLinearMap.comp (fderiv ℝ f' x) := by
    rw [EventuallyEq.fderiv_eq hev_it1]
    have hlin := ((continuousMultilinearCurryFin1 ℝ Plane ℝ).symm.toContinuousLinearMap).hasFDerivAt
      (x := f' x)
    exact (hlin.comp x (hf'.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [hf1_eq]
  simp

private noncomputable def logQ (n : ℕ) (x : Plane) : ℝ :=
  Real.log 4 - 2 * Real.log (1 - ‖x‖ ^ 2) + pert n x

private lemma log_q_eqOn (n : ℕ) : EqOn (fun y => Real.log (q n y)) (logQ n) disk := by
  intro y hy
  have hr := one_sub_norm_sq_pos hy
  have hpos : (1 - ‖y‖ ^ 2) ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  dsimp [q, qBase, logQ]
  rw [Real.log_mul (div_pos (by norm_num) (sq_pos_of_pos hr)).ne' (Real.exp_pos _).ne',
    Real.log_div (by norm_num) hpos, Real.log_pow, Real.log_exp]
  ring

private lemma contDiffAt_logQ (n : ℕ) {x : Plane} (hx : x ∈ disk) : ContDiffAt ℝ 2 (logQ n) x := by
  have hlog : ContDiffAt ℝ 2 (fun y : Plane => Real.log (1 - ‖y‖ ^ 2)) x :=
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt).log (one_sub_norm_sq_pos hx).ne'
  exact (contDiffAt_const.sub (contDiffAt_const.mul hlog)).add (contDiff_pert 2 n).contDiffAt

private lemma second_deriv_logQ_slice (n : ℕ) {x v : Plane} (hx : x ∈ disk) (hv : ‖v‖ = 1) :
    deriv (deriv (fun t : ℝ => logQ n (x + t • v))) 0 =
      (4 * (1 - ‖x‖ ^ 2) + 8 * (inner ℝ x v) ^ 2) / (1 - ‖x‖ ^ 2) ^ 2 -
        (1 / 10 : ℝ) * (proj0 v) ^ 2 * Real.cos (((n : ℝ) + 1) * proj0 x) := by
  let r : ℝ := 1 - ‖x‖ ^ 2
  have hr : 0 < r := one_sub_norm_sq_pos hx
  let α : ℝ := inner ℝ x v
  let β : ℝ := proj0 v
  let k : ℝ := (n : ℝ) + 1
  let c : ℝ := 1 / (10 * k ^ 2)
  let φ : ℝ → ℝ := fun t => r - 2 * α * t - t ^ 2
  have hφ_eq : ∀ t : ℝ, 1 - ‖x + t • v‖ ^ 2 = φ t := by
    intro t
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs, hv,
      one_pow, mul_one]
    dsimp [φ, r, α]
    ring
  have hφ_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < φ t := by
    have hcont : Continuous φ := by continuity
    exact hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa [φ] using hr))
  have hderiv1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s => logQ n (x + s • v)) t =
        2 * (2 * α + 2 * t) / φ t - c * k * β * Real.sin (k * proj0 x + k * β * t) := by
    filter_upwards [hφ_pos] with t ht
    have hφ' : HasDerivAt φ (-2 * α - 2 * t) t := by
      have h1 : HasDerivAt (fun s => r - 2 * α * s) (-2 * α) t :=
        ((hasDerivAt_const t r).fun_sub ((hasDerivAt_id t).const_mul (2 * α))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hlogφ : HasDerivAt (fun s => Real.log (φ s)) ((-2 * α - 2 * t) / φ t) t :=
      hφ'.log ht.ne'
    have hlin_p : HasDerivAt (fun s => k * proj0 x + k * β * s) (k * β) t :=
      ((hasDerivAt_const t (k * proj0 x)).fun_add ((hasDerivAt_id t).const_mul (k * β))).congr_deriv
        (by ring)
    have hpert' : HasDerivAt (fun s => pert n (x + s • v))
        (-c * k * β * Real.sin (k * proj0 x + k * β * t)) t := by
      have hcos := (Real.hasDerivAt_cos (k * proj0 x + k * β * t)).comp t hlin_p
      have hmul : HasDerivAt (fun s => c * Real.cos (k * proj0 x + k * β * s))
          (-c * k * β * Real.sin (k * proj0 x + k * β * t)) t :=
        (hcos.const_mul c).congr_deriv (by ring)
      refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp [pert, k, c, β]
      rw [map_add, map_smul, smul_eq_mul]
      ring_nf
    have htot := ((hasDerivAt_const t (Real.log 4)).fun_sub (hlogφ.const_mul 2)).fun_add hpert'
    have hEq : (fun s => logQ n (x + s • v)) =
        (fun s => Real.log 4 - 2 * Real.log (φ s) + pert n (x + s • v)) := by
      ext s
      dsimp [logQ]
      rw [hφ_eq s]
    rw [hEq]
    refine htot.deriv.trans ?_
    ring
  rw [EventuallyEq.deriv_eq hderiv1]
  have hφ0 : HasDerivAt φ (-2 * α) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => r - 2 * α * s) (-2 * α) 0 :=
      ((hasDerivAt_const (0 : ℝ) r).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul (2 * α))).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hnum0 : HasDerivAt (fun s : ℝ => 2 * (2 * α + 2 * s)) 4 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (2 * α)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul 2)).const_mul 2
    exact h.congr_deriv (by ring)
  have hφ0_val : φ 0 = r := by simp [φ]
  have hdiv0 := hnum0.fun_div hφ0 (by rw [hφ0_val]; exact hr.ne')
  have hlin0 : HasDerivAt (fun s => k * proj0 x + k * β * s) (k * β) 0 :=
    ((hasDerivAt_const (0 : ℝ) (k * proj0 x)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (k * β))).congr_deriv (by ring)
  have hsin0 : HasDerivAt (fun s => c * k * β * Real.sin (k * proj0 x + k * β * s))
      (c * k ^ 2 * β ^ 2 * Real.cos (k * proj0 x)) 0 := by
    have hs := (Real.hasDerivAt_sin (k * proj0 x + k * β * 0)).comp 0 hlin0
    refine (hs.const_mul (c * k * β)).congr_deriv ?_
    simp [pow_two]
    ring
  have hfinal := (hdiv0.fun_sub hsin0).deriv
  rw [hfinal, hφ0_val]
  have hk_ne : k ≠ 0 := by positivity
  have hck : c * k ^ 2 = 1 / 10 := by
    dsimp [c]
    field_simp [hk_ne]
  simp only [mul_zero, add_zero]
  rw [show c * k ^ 2 * β ^ 2 * Real.cos (k * proj0 x) =
      (1 / 10 : ℝ) * β ^ 2 * Real.cos (k * proj0 x) by rw [hck]]
  ring

private lemma curvature_q_bounds (n : ℕ) {x : Plane} (hx : x ∈ disk) :
    -2 ≤ curvature (q n) x ∧ curvature (q n) x ≤ -(1 / 2 : ℝ) := by
  let b := stdOrthonormalBasis ℝ Plane
  let ι := Fin (Module.finrank ℝ Plane)
  have hdim : Fintype.card ι = 2 := by simp [ι, Plane]
  have hlap_eq : InnerProductSpace.laplacianWithin (fun y => Real.log (q n y)) disk x =
      ∑ i : ι, iteratedFDerivWithin ℝ 2 (fun y => Real.log (q n y)) disk x ![b i, b i] :=
    InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis
      (f := fun y => Real.log (q n y)) isOpen_ball.uniqueDiffOn hx
  have hcongr_set : ∀ i : ι,
      iteratedFDerivWithin ℝ 2 (fun y => Real.log (q n y)) disk x ![b i, b i] =
        iteratedFDeriv ℝ 2 (logQ n) x ![b i, b i] := by
    intro i
    rw [iteratedFDerivWithin_congr (log_q_eqOn n) hx]
    have hset : disk =ᶠ[𝓝 x] univ := Filter.eventuallyEq_univ.mpr (isOpen_ball.mem_nhds hx)
    rw [iteratedFDerivWithin_congr_set hset 2, iteratedFDerivWithin_univ]
  have hlap_val : InnerProductSpace.laplacianWithin (fun y => Real.log (q n y)) disk x =
      2 * qBase x - (1 / 10 : ℝ) * Real.cos (((n : ℝ) + 1) * proj0 x) := by
    rw [hlap_eq]
    have hsum1 : ∑ i : ι, iteratedFDerivWithin ℝ 2 (fun y => Real.log (q n y)) disk x
        ![b i, b i] =
        ∑ i : ι,
          ((4 * (1 - ‖x‖ ^ 2) + 8 * (inner ℝ x (b i)) ^ 2) / (1 - ‖x‖ ^ 2) ^ 2 -
            (1 / 10 : ℝ) * (proj0 (b i)) ^ 2 * Real.cos (((n : ℝ) + 1) * proj0 x)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcongr_set i, iteratedFDeriv_two_diag (contDiffAt_logQ n hx)]
      exact second_deriv_logQ_slice n hx (b.orthonormal.norm_eq_one i)
    rw [hsum1, Finset.sum_sub_distrib]
    have hpart1 : ∑ i : ι,
        (4 * (1 - ‖x‖ ^ 2) + 8 * (inner ℝ x (b i)) ^ 2) / (1 - ‖x‖ ^ 2) ^ 2 =
        2 * qBase x := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hdim,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hpar : ∑ i : ι, (inner ℝ x (b i)) ^ 2 = ‖x‖ ^ 2 := by
        simpa [real_inner_comm] using b.sum_sq_inner_right x
      rw [hpar, qBase]
      have hr : (1 - ‖x‖ ^ 2) ^ 2 ≠ 0 := (sq_pos_of_pos (one_sub_norm_sq_pos hx)).ne'
      field_simp [hr]
      ring
    have hpart2 : ∑ i : ι,
        (1 / 10 : ℝ) * (proj0 (b i)) ^ 2 * Real.cos (((n : ℝ) + 1) * proj0 x) =
        (1 / 10 : ℝ) * Real.cos (((n : ℝ) + 1) * proj0 x) := by
      have hfactor : ∀ i : ι,
          (1 / 10 : ℝ) * (proj0 (b i)) ^ 2 * Real.cos (((n : ℝ) + 1) * proj0 x) =
          (proj0 (b i)) ^ 2 * ((1 / 10 : ℝ) * Real.cos (((n : ℝ) + 1) * proj0 x)) := fun i => by ring
      simp_rw [hfactor, ← Finset.sum_mul, proj0_eq_inner]
      have hpar : ∑ i : ι, (inner ℝ (b i) e0) ^ 2 = ‖e0‖ ^ 2 := b.sum_sq_inner_right e0
      rw [hpar, norm_e0]
      norm_num
    rw [hpart1, hpart2]
  rw [curvature, hlap_val, q]
  have hq4 : 4 ≤ qBase x := qBase_ge_four hx
  have hexp := exp_neg_pert_bounds n x
  have hcos : |Real.cos (((n : ℝ) + 1) * proj0 x)| ≤ 1 := Real.abs_cos_le_one _
  have hcurv_eq : -(2 * qBase x - (1 / 10 : ℝ) * Real.cos (((n : ℝ) + 1) * proj0 x)) /
      (2 * (qBase x * Real.exp (pert n x))) =
      (-1 + Real.cos (((n : ℝ) + 1) * proj0 x) / (20 * qBase x)) * Real.exp (-pert n x) := by
    rw [Real.exp_neg]
    have hq0 : qBase x ≠ 0 := by linarith
    have he0 : Real.exp (pert n x) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hq0, he0]
    ring
  rw [hcurv_eq]
  have h20q : 0 < 20 * qBase x := by linarith
  have hrem_abs : |Real.cos (((n : ℝ) + 1) * proj0 x) / (20 * qBase x)| ≤ 1 / 80 := by
    rw [abs_div, abs_of_pos h20q]
    calc
      |Real.cos (((n : ℝ) + 1) * proj0 x)| / (20 * qBase x)
        ≤ 1 / (20 * qBase x) := div_le_div_of_nonneg_right hcos h20q.le
      _ ≤ 1 / 80 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hrem := abs_le.mp hrem_abs
  constructor <;> nlinarith

private lemma second_deriv_qBase_zero :
    iteratedFDeriv ℝ 2 qBase 0 ![e0, e0] = 16 := by
  have h0disk : (0 : Plane) ∈ disk := by simp [disk]
  rw [iteratedFDeriv_two_diag
    ((contDiffOn_qBase 2).contDiffAt (isOpen_ball.mem_nhds h0disk))]
  have hslice_eq : (fun t : ℝ => qBase (0 + t • e0)) = fun t : ℝ => 4 / (1 - t ^ 2) ^ 2 := by
    ext t
    rw [zero_add, qBase, norm_smul, Real.norm_eq_abs, norm_e0, mul_one, sq_abs]
  rw [hslice_eq]
  have hderiv1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ => 4 / (1 - s ^ 2) ^ 2) t = 16 * t / (1 - t ^ 2) ^ 3 := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)] with t ht
    have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hsq : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) (2 * (1 - t ^ 2) * (-2 * t)) t := by
      have hbase : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      simpa using hbase.fun_pow 2
    have hdiv := (hasDerivAt_const t (4 : ℝ)).fun_div hsq (pow_ne_zero 2 h1t)
    refine hdiv.deriv.trans ?_
    field_simp [h1t]
    ring
  rw [EventuallyEq.deriv_eq hderiv1]
  have hnum : HasDerivAt (fun s : ℝ => 16 * s) 16 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 16
  have hden : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 3) 0 0 := by
    have hbase : HasDerivAt (fun s : ℝ => 1 - s ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))
    simpa using hbase.fun_pow 3
  have htot := (hnum.fun_div hden (by norm_num)).deriv
  simpa using htot

private lemma second_deriv_q_zero (n : ℕ) :
    iteratedFDeriv ℝ 2 (q n) 0 ![e0, e0] =
      (78 / 5 : ℝ) * Real.exp (1 / (10 * ((n : ℝ) + 1) ^ 2)) := by
  have h0disk : (0 : Plane) ∈ disk := by simp [disk]
  rw [iteratedFDeriv_two_diag
    ((contDiffOn_q 2 n).contDiffAt (isOpen_ball.mem_nhds h0disk))]
  let k : ℝ := (n : ℝ) + 1
  let c : ℝ := 1 / (10 * k ^ 2)
  have hslice : ∀ t : ℝ, q n (0 + t • e0) =
      (4 / (1 - t ^ 2) ^ 2) * Real.exp (c * Real.cos (k * t)) := by
    intro t
    rw [zero_add, q, qBase, pert, norm_smul, Real.norm_eq_abs, norm_e0, mul_one, sq_abs,
      map_smul, smul_eq_mul, proj0_e0, mul_one]
    dsimp [k, c]
    ring_nf
  have hderiv1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ => q n (0 + s • e0)) t =
        (16 * t / (1 - t ^ 2) ^ 3) * Real.exp (c * Real.cos (k * t)) +
        (4 / (1 - t ^ 2) ^ 2) * (Real.exp (c * Real.cos (k * t)) * (-c * k * Real.sin (k * t))) := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)] with t ht
    have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have ha : HasDerivAt (fun s : ℝ => 4 / (1 - s ^ 2) ^ 2) (16 * t / (1 - t ^ 2) ^ 3) t := by
      have hbase : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      have hdiv := (hasDerivAt_const t (4 : ℝ)).fun_div (hbase.fun_pow 2) (pow_ne_zero 2 h1t)
      refine hdiv.congr_deriv ?_
      field_simp [h1t]
      ring
    have hb : HasDerivAt (fun s : ℝ => Real.exp (c * Real.cos (k * s)))
        (Real.exp (c * Real.cos (k * t)) * (-c * k * Real.sin (k * t))) t := by
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (k * s)) (-Real.sin (k * t) * k) t := by
        simpa using ((hasDerivAt_id t).const_mul k).cos
      have harg : HasDerivAt (fun s : ℝ => c * Real.cos (k * s)) (-c * k * Real.sin (k * t)) t :=
        (hcos.const_mul c).congr_deriv (by ring)
      simpa [mul_assoc] using harg.exp
    have hmul := ha.fun_mul hb
    exact (hmul.congr_of_eventuallyEq (Eventually.of_forall hslice)).deriv
  rw [EventuallyEq.deriv_eq hderiv1]
  have ha0 : HasDerivAt (fun s : ℝ => 16 * s / (1 - s ^ 2) ^ 3) 16 0 := by
    have hnum : HasDerivAt (fun s : ℝ => 16 * s) 16 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 16
    have hden : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 3) 0 0 := by
      have hbase : HasDerivAt (fun s : ℝ => 1 - s ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))
      simpa using hbase.fun_pow 3
    simpa using hnum.fun_div hden (by norm_num)
  have hb0_val : HasDerivAt (fun s : ℝ => Real.exp (c * Real.cos (k * s))) 0 0 := by
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (k * s)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).cos
    simpa using (hcos.const_mul c).exp
  have hterm1 : HasDerivAt (fun s : ℝ => (16 * s / (1 - s ^ 2) ^ 3) * Real.exp (c * Real.cos (k * s)))
      (16 * Real.exp c) 0 := by
    simpa using ha0.fun_mul hb0_val
  have hterm2_a : HasDerivAt (fun s : ℝ => 4 / (1 - s ^ 2) ^ 2) 0 0 := by
    have hbase : HasDerivAt (fun s : ℝ => 1 - s ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))
    simpa using (hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_div (hbase.fun_pow 2) (by norm_num)
  have hterm2_b : HasDerivAt
      (fun s : ℝ => Real.exp (c * Real.cos (k * s)) * (-c * k * Real.sin (k * s)))
      (Real.exp c * (-c * k ^ 2)) 0 := by
    have hsin : HasDerivAt (fun s : ℝ => -c * k * Real.sin (k * s)) (-c * k ^ 2) 0 := by
      have hs : HasDerivAt (fun s : ℝ => Real.sin (k * s)) k 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).sin
      refine (hs.const_mul (-c * k)).congr_deriv ?_
      ring
    simpa using hb0_val.fun_mul hsin
  have hterm2 : HasDerivAt
      (fun s : ℝ => (4 / (1 - s ^ 2) ^ 2) * (Real.exp (c * Real.cos (k * s)) * (-c * k * Real.sin (k * s))))
      (4 * (Real.exp c * (-c * k ^ 2))) 0 := by
    simpa using hterm2_a.fun_mul hterm2_b
  have hsum := (hterm1.fun_add hterm2).deriv
  rw [hsum]
  have hk_ne : k ≠ 0 := by positivity
  have hck : c * k ^ 2 = 1 / 10 := by
    dsimp [c]
    field_simp [hk_ne]
  rw [show 4 * (Real.exp c * (-c * k ^ 2)) = -(4 / 10 : ℝ) * Real.exp c by
    calc
      4 * (Real.exp c * (-c * k ^ 2)) = -4 * (c * k ^ 2) * Real.exp c := by ring
      _ = -4 * (1 / 10) * Real.exp c := by rw [hck]
      _ = -(4 / 10 : ℝ) * Real.exp c := by ring]
  dsimp [c, k]
  ring

end OMA.P_mo_472066

/-- Disproof of `OMA.S_mo_472066.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472066.main) := by
  intro hmain
  obtain ⟨φ, q₀, hφ_mono, hq₀_sm, hlim⟩ :=
    hmain (1 / 2) 2 (by norm_num) (by norm_num) OMA.P_mo_472066.q
      OMA.P_mo_472066.smoothMetric_q OMA.P_mo_472066.curvature_q_bounds
  let K : Set Plane := closedBall 0 (1 / 2)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (1 / 2)
  have hK_sub : K ⊆ disk := closedBall_subset_ball (by norm_num)
  have hq₀_eq : ∀ y ∈ K, q₀ y = OMA.P_mo_472066.qBase y := by
    intro y hy
    have h0_unif := hlim 0 K hK_comp hK_sub
    have h0_pt := h0_unif.tendsto_at hy
    have h0_val : Tendsto (fun n => OMA.P_mo_472066.q (φ n) y) atTop (𝓝 (q₀ y)) := by
      have hev := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Plane) ℝ
        Fin.elim0).continuous.tendsto _).comp h0_pt
      refine hev.congr fun n => ?_
      simp [iteratedFDerivWithin_zero_apply]
    have hpert_lim : Tendsto (fun n => OMA.P_mo_472066.pert (φ n) y) atTop (𝓝 0) := by
      have hbound : ∀ n : ℕ, ‖OMA.P_mo_472066.pert (φ n) y‖ ≤ 1 / (10 * ((n : ℝ) + 1) ^ 2) := by
        intro n
        rw [Real.norm_eq_abs, OMA.P_mo_472066.pert, abs_div]
        have hn : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
        have hden : 10 * ((n : ℝ) + 1) ^ 2 ≤ |10 * ((φ n : ℝ) + 1) ^ 2| := by
          have hpos : 0 < 10 * ((φ n : ℝ) + 1) ^ 2 := by positivity
          rw [abs_of_pos hpos]
          nlinarith
        calc
          |Real.cos (((φ n : ℝ) + 1) * OMA.P_mo_472066.proj0 y)| / |10 * ((φ n : ℝ) + 1) ^ 2|
            ≤ 1 / |10 * ((φ n : ℝ) + 1) ^ 2| :=
              div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
          _ ≤ 1 / (10 * ((n : ℝ) + 1) ^ 2) :=
              one_div_le_one_div_of_le (by positivity) hden
      have hlim_rhs : Tendsto (fun n : ℕ => (1 : ℝ) / (10 * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
        have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop
          (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht).const_mul_atTop (by norm_num : (0 : ℝ) < 10))
      exact squeeze_zero_norm hbound hlim_rhs
    have hbase_lim : Tendsto (fun n => OMA.P_mo_472066.q (φ n) y) atTop
        (𝓝 (OMA.P_mo_472066.qBase y)) := by
      have h : Tendsto (fun n => OMA.P_mo_472066.qBase y * Real.exp (OMA.P_mo_472066.pert (φ n) y))
          atTop (𝓝 (OMA.P_mo_472066.qBase y * Real.exp 0)) :=
        tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hpert_lim)
      simpa [OMA.P_mo_472066.q] using h
    exact tendsto_nhds_unique h0_val hbase_lim
  have h2_lim : Tendsto (fun n => iteratedFDerivWithin ℝ 2 (OMA.P_mo_472066.q (φ n)) disk 0
      ![OMA.P_mo_472066.e0, OMA.P_mo_472066.e0]) atTop
      (𝓝 (iteratedFDerivWithin ℝ 2 q₀ disk 0 ![OMA.P_mo_472066.e0, OMA.P_mo_472066.e0])) := by
    have h2_unif := hlim 2 K hK_comp hK_sub
    have h2_pt := h2_unif.tendsto_at (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Plane) ℝ
      ![OMA.P_mo_472066.e0, OMA.P_mo_472066.e0]).continuous.tendsto _).comp h2_pt
  have h0disk : (0 : Plane) ∈ disk := by simp [disk]
  have hset : disk =ᶠ[𝓝 (0 : Plane)] univ := Filter.eventuallyEq_univ.mpr (isOpen_ball.mem_nhds h0disk)
  have hq₀_eq_ball : EqOn q₀ OMA.P_mo_472066.qBase (ball 0 (1 / 2)) :=
    fun y hy => hq₀_eq y (ball_subset_closedBall hy)
  have hset_half : disk =ᶠ[𝓝 (0 : Plane)] ball 0 (1 / 2) :=
    hset.trans
      (Filter.eventuallyEq_univ.mpr (isOpen_ball.mem_nhds (by simp : (0 : Plane) ∈ ball 0 (1 / 2)))).symm
  have hset_half_u : (ball (0 : Plane) (1 / 2)) =ᶠ[𝓝 (0 : Plane)] univ :=
    Filter.eventuallyEq_univ.mpr (isOpen_ball.mem_nhds (by simp : (0 : Plane) ∈ ball 0 (1 / 2)))
  have hq₀_val : iteratedFDerivWithin ℝ 2 q₀ disk 0 ![OMA.P_mo_472066.e0, OMA.P_mo_472066.e0] = 16 := by
    rw [iteratedFDerivWithin_congr_set hset_half 2,
      iteratedFDerivWithin_congr hq₀_eq_ball (by simp : (0 : Plane) ∈ ball 0 (1 / 2)),
      iteratedFDerivWithin_congr_set hset_half_u 2, iteratedFDerivWithin_univ]
    exact OMA.P_mo_472066.second_deriv_qBase_zero
  rw [hq₀_val] at h2_lim
  have h2_lim' : Tendsto (fun n =>
      (78 / 5 : ℝ) * Real.exp (1 / (10 * ((φ n : ℝ) + 1) ^ 2))) atTop (𝓝 16) := by
    refine h2_lim.congr (fun n => ?_)
    rw [iteratedFDerivWithin_congr_set hset 2, iteratedFDerivWithin_univ,
      OMA.P_mo_472066.second_deriv_q_zero]
  have hexp_lim : Tendsto (fun n : ℕ =>
      (78 / 5 : ℝ) * Real.exp (1 / (10 * ((φ n : ℝ) + 1) ^ 2))) atTop (𝓝 (78 / 5 : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ => 1 / (10 * ((φ n : ℝ) + 1) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht).const_mul_atTop (by norm_num : (0 : ℝ) < 10))
    simpa using tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hinv)
  have hcontra : (78 / 5 : ℝ) = 16 := tendsto_nhds_unique hexp_lim h2_lim'
  norm_num at hcontra
