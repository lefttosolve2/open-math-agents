import OMAStatements.S_mo_462093

open OMA.S_mo_462093
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology BigOperators

namespace OMA.P_mo_462093

lemma diag_bound (w : ℕ → ℝ) (hw : ∀ n, 0 < w n ∧ w n ≤ 1) (x : E) (n : ℕ) :
    ‖w n * x n‖ ≤ ‖x n‖ := by
  rw [norm_mul, Real.norm_eq_abs (w n), abs_of_pos (hw n).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw n).2

noncomputable def diag (w : ℕ → ℝ) (hw : ∀ n, 0 < w n ∧ w n ≤ 1) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => w n * x n, (lp.memℓp x).mono' (diag_bound w hw x)⟩
      map_add' := by intro x y; ext n; exact mul_add _ _ _
      map_smul' := by intro c x; ext n; change w n * (c * x n) = c * (w n * x n); ring }
    1 (by
      intro x
      rw [one_mul]
      apply lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x)
      rw [lp.norm_rpow_eq_tsum (by norm_num) x]
      apply Summable.tsum_le_tsum
      · intro n; exact Real.rpow_le_rpow (norm_nonneg _) (diag_bound w hw x n) (by positivity)
      · exact (lp.memℓp _).summable (by norm_num)
      · exact (lp.memℓp x).summable (by norm_num))

lemma diag_apply (w : ℕ → ℝ) (hw : ∀ n, 0 < w n ∧ w n ≤ 1) (x : E) (n : ℕ) :
    diag w hw x n = w n * x n := rfl

lemma diag_single (w : ℕ → ℝ) (hw : ∀ n, 0 < w n ∧ w n ≤ 1) (n : ℕ) (a : ℝ) :
    diag w hw (lp.single 2 n a) = (lp.single 2 n (w n * a) : E) := by
  ext k
  rw [diag_apply]
  by_cases h : k = n
  · subst k; simp
  · simp [lp.single_apply_ne, h]

lemma diag_inj (w : ℕ → ℝ) (hw : ∀ n, 0 < w n ∧ w n ≤ 1) :
    Function.Injective (diag w hw) := by
  intro x y h
  ext n
  have h' := congrArg (fun z : E => z n) h
  simp only [diag_apply] at h'
  exact mul_left_cancel₀ (hw n).1.ne' h'

lemma diag_dense (w : ℕ → ℝ) (hw : ∀ n, 0 < w n ∧ w n ≤ 1) :
    DenseRange (diag w hw) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x).tendsto_sum_nat
  filter_upwards with n
  refine ⟨∑ k ∈ Finset.range n, (lp.single 2 k (x k / w k) : E), ?_⟩
  simp only [map_sum, diag_single]
  congr 1
  ext k
  rw [mul_div_cancel₀ _ (hw k).1.ne']

lemma sep : SeparableSpace E := by
  let F (n : ℕ) (a : Fin n → ℝ) : E := ∑ k : Fin n, lp.single 2 k.val (a k)
  have hF (n : ℕ) : Continuous (F n) := by
    unfold F
    exact continuous_finset_sum _ fun k _ => (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 k.val).continuous.comp (continuous_apply k)
  apply isSeparable_univ_iff.mp
  apply (IsSeparable.iUnion (fun n => isSeparable_range (hF n))).closure.mono
  intro x _
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x).tendsto_sum_nat
  filter_upwards with n
  apply mem_iUnion_of_mem n
  refine ⟨fun k => x k.val, ?_⟩
  exact Fin.sum_univ_eq_sum_range (fun k => (lp.single 2 k (x k) : E)) n

noncomputable def ctr (n : ℕ) : ℝ := 1 / (n + 2 : ℝ)
noncomputable def bump (n : ℕ) : ContDiffBump (ctr n) :=
  ⟨ctr n / 4, ctr n / 2, by unfold ctr; positivity, by
    have : 0 < ctr n := by unfold ctr; positivity
    linarith⟩

noncomputable def part (n : ℕ) (t : ℝ) : E :=
  ((n + 2 : ℝ)^2 * bump n t) • lp.single 2 n (1 : ℝ)

lemma part_smooth (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (part n) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => (n + 2 : ℝ)^2 * bump n t) :=
    contDiff_const.mul (bump n).contDiff
  exact h.smul (contDiff_const (c := (lp.single 2 n (1 : ℝ) : E)))

lemma part_compact (n : ℕ) : HasCompactSupport (part n) := by
  apply (bump n).hasCompactSupport.comp_left (g := fun a : ℝ => ((n + 2 : ℝ)^2 * a) • (lp.single 2 n (1 : ℝ) : E))
  simp

lemma part_eventually (t : ℝ) : ∀ᶠ n : ℕ in atTop, part n t = 0 := by
  have hc (n : ℕ) : 0 < ctr n := by unfold ctr; positivity
  have hz (n : ℕ) (h : ctr n / 2 ≤ dist t (ctr n)) : part n t = 0 := by
    unfold part
    rw [(bump n).zero_of_le_dist h, mul_zero, zero_smul]
  by_cases ht : t ≤ 0
  · exact Eventually.of_forall fun n => hz n (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hc n])]; linarith [hc n])
  · have hlim : Tendsto ctr atTop (𝓝 0) := by
      unfold ctr
      convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) using 1
      ext n; simp [Function.comp_def]; push_cast; ring
    filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < t / 2 by linarith))] with n hn
    exact hz n (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)

lemma part_sum (t : ℝ) : Summable (fun n => part n t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (part_eventually t)
  exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn => hN n (by simpa using hn)

lemma weights : ∃ w : ℕ → ℝ, (∀ n, 0 < w n ∧ w n ≤ 1) ∧
    ∀ k n t, k ≤ 1 → ‖iteratedFDeriv ℝ k (fun x => w n • part n x) t‖ ≤ ((1 : ℝ)/2)^n := by
  have H (k n : ℕ) : ∃ C, ∀ t, ‖iteratedFDeriv ℝ k (part n) t‖ ≤ C :=
    ((part_compact n).iteratedFDeriv k).exists_bound_of_continuous
      ((part_smooth n).continuous_iteratedFDeriv (mod_cast le_top))
  choose C hC using H
  let w (n : ℕ) := ((1 : ℝ)/2)^n / (1 + |C 0 n| + |C 1 n|)
  have hd (n : ℕ) : 0 < 1 + |C 0 n| + |C 1 n| := by positivity
  have hw (n : ℕ) : 0 < w n := by unfold w; positivity
  refine ⟨w, fun n => ⟨hw n, ?_⟩, ?_⟩
  · apply (div_le_one (hd n)).2
    have hh : ((1 : ℝ)/2)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [abs_nonneg (C 0 n), abs_nonneg (C 1 n)]
  · intro k n t hk
    rw [iteratedFDeriv_const_smul_apply' ((part_smooth n).of_le (mod_cast le_top)).contDiffAt, norm_smul, Real.norm_eq_abs, abs_of_pos (hw n)]
    change _ / _ * _ ≤ _
    have hc : ‖iteratedFDeriv ℝ k (part n) t‖ ≤ 1 + |C 0 n| + |C 1 n| := by
      interval_cases k <;> linarith [hC 0 n t, hC 1 n t, abs_nonneg (C 0 n), abs_nonneg (C 1 n), le_abs_self (C 0 n), le_abs_self (C 1 n)]
    calc
      _ ≤ (((1 : ℝ)/2)^n / (1 + |C 0 n| + |C 1 n|)) * (1 + |C 0 n| + |C 1 n|) :=
        mul_le_mul_of_nonneg_left hc (hw n).le
      _ = _ := div_mul_cancel₀ _ (hd n).ne'

end OMA.P_mo_462093

open OMA.P_mo_462093

theorem OMA.solution : type_of% @OMA.S_mo_462093.main := by
  classical
  letI : SeparableSpace E := sep
  obtain ⟨w,hw,hb⟩ := weights
  let i := diag w hw
  let j : E →L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp i
  let u (t : ℝ) : E := ∑' n, part n t
  have hi : ContDiff ℝ 1 (fun t => i (u t)) := by
    have he (t : ℝ) : i (u t) = ∑' n, w n • part n t := by
      rw [show u t = ∑' n, part n t from rfl, i.map_tsum (part_sum t)]
      congr 1
      funext n
      simp only [i, part, map_smul, diag_single, mul_one]
      have hsingle : (lp.single 2 n (w n) : E) = w n • lp.single 2 n (1 : ℝ) := by
        rw [← lp.single_smul]; simp
      rw [hsingle, smul_comm]
    simp_rw [he]
    apply contDiff_tsum (v := fun _ n => ((1 : ℝ)/2)^n)
    · intro n; exact ((part_smooth n).of_le (mod_cast le_top)).const_smul _
    · intro k hk; exact summable_geometric_two
    · intro k n t hk; exact hb k n t (by exact_mod_cast hk)
  have hj : ContDiff ℝ 1 (fun t => j (i (u t))) := j.contDiff.comp hi
  have hum : StronglyMeasurable u := by
    apply stronglyMeasurable_of_tendsto atTop (f := fun N t => ∑ n ∈ Finset.range N, part n t)
    · intro N
      exact (continuous_finset_sum _ fun n _ => (part_smooth n).continuous).stronglyMeasurable
    · rw [tendsto_pi_nhds]
      exact fun t => (part_sum t).hasSum.tendsto_sum_nat
  refine ⟨i,j,u,inferInstance,inferInstance,diag_inj w hw,diag_dense w hw,?_,?_,?_,hum,?_,hj,?_⟩
  · exact (InnerProductSpace.toDual ℝ E).injective.comp (diag_inj w hw)
  · exact (InnerProductSpace.toDual ℝ E).surjective.denseRange.comp (diag_dense w hw) (InnerProductSpace.toDual ℝ E).continuous
  · intro v h
    change inner ℝ (i h) v = inner ℝ h (i v)
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; funext n
    simp [i, diag_apply, RCLike.inner_apply, mul_assoc, mul_comm, mul_left_comm]
  · exact (hi.norm_sq ℝ).contDiffOn.absolutelyContinuousOnInterval
  · intro p q hp hp' hq hq' hpq
    constructor
    · have hc := hj.continuous_deriv (by norm_num)
      obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
      apply MemLp.of_bound hc.stronglyMeasurable.aestronglyMeasurable C
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hC t (Ioo_subset_Icc_self ht)
    · intro h
      have hI : IntegrableOn (fun t => ‖u t‖) (Ioo (0:ℝ) 1) := (memLp_one_iff_integrable.mp (h.mono_exponent hp.le)).norm
      obtain ⟨n,hn⟩ := exists_nat_gt (2 * ∫ t in Ioo (0:ℝ) 1, ‖u t‖)
      let s := Icc (3 * ctr n / 4) (5 * ctr n / 4)
      have hc : 0 < ctr n := by unfold ctr; positivity
      have hc' : ctr n ≤ 1/2 := by unfold ctr; apply (div_le_iff₀ (by positivity)).2; nlinarith
      have hs : s ⊆ Ioo (0:ℝ) 1 := by intro t ht; exact ⟨by have := ht.1; linarith, by have := ht.2; linarith⟩
      have hcoord (t : ℝ) (ht : t ∈ s) : (n + 2 : ℝ)^2 ≤ ‖u t‖ := by
        have hbump : bump n t = 1 := by
          apply (bump n).one_of_mem_closedBall
          rw [Metric.mem_closedBall, Real.dist_eq]
          apply abs_le.mpr
          change - (ctr n / 4) ≤ t - ctr n ∧ t - ctr n ≤ ctr n / 4
          exact ⟨by have := ht.1; linarith, by have := ht.2; linarith⟩
        have huv : u t n = (n + 2 : ℝ)^2 := by
          change (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n) (u t) = _
          rw [show u t = ∑' k, part k t from rfl, (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).map_tsum (part_sum t), tsum_eq_single n]
          · simp [part, lp.evalCLM, hbump]
          · intro k hk; simp [part, lp.evalCLM, lp.single_apply_ne, Ne.symm hk]
        have := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u t) n
        rwa [huv, Real.norm_of_nonneg (by positivity)] at this
      have hlow := setIntegral_ge_of_const_le_real (s := s) (μ := volume) measurableSet_Icc (by simp [s]) (fun t ht => hcoord t ht) (hI.mono_set hs)
      have hupp := setIntegral_mono_set hI (Filter.Eventually.of_forall fun t => norm_nonneg (u t)) (Filter.Eventually.of_forall hs)
      have hmeasure : volume.real s = ctr n / 2 := by
        simp [s, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (show 0 ≤ 5 * ctr n / 4 - 3 * ctr n / 4 by linarith)]
        <;> ring
      rw [hmeasure] at hlow
      have hcn : (n + 2 : ℝ) * ctr n = 1 := by unfold ctr; field_simp
      have heq : (n+2:ℝ)^2 * (ctr n / 2) = (n+2:ℝ)/2 := by
        calc
          _ = (n+2:ℝ) * ((n+2:ℝ) * ctr n) / 2 := by ring
          _ = _ := by rw [hcn, mul_one]
      rw [heq] at hlow
      have hcomb := hlow.trans hupp
      linarith [hcomb, hn]
