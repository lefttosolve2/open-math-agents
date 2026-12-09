import OMAStatements.S_mo_200670
import Mathlib

namespace Work200670

open MeasureTheory Set Filter Topology OMA.S_mo_200670
open scoped ENNReal

/-! ### Section 0: Small ContDiff helpers -/

private lemma nat_le_top_withTop (m : ℕ) : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by
  exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)

private lemma cont_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) :
    Continuous (iteratedDeriv m f) :=
  hf.continuous_iteratedDeriv m (nat_le_top_withTop m)

private lemma cd_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) + 1) f := by simpa using hf
  exact (contDiff_succ_iff_deriv.mp h1).2.2

private lemma cd_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m f) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact cd_deriv ih

private lemma diff_of_cd {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

private lemma hasDerivAt_of_cd {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  (diff_of_cd hf).differentiableAt.hasDerivAt

private lemma cont_deriv_of_cd {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (deriv f) :=
  (cd_deriv hf).continuous

/-! ### Section 1: L2Ioo and SobolevAmbient bridges + 1D H^k = W^{k,2} density -/

private lemma mu01_isFinite : IsFiniteMeasure mu01 := by
  refine ⟨?_⟩
  simp [mu01, Real.volume_Ioo]

private lemma memLp_of_continuous {g : ℝ → ℝ} (hg : Continuous g) : MemLp g 2 mu01 := by
  have : IsFiniteMeasure mu01 := mu01_isFinite
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private noncomputable def smoothToL2 (g : ℝ → ℝ) (hg : Continuous g) : L2Ioo :=
  (memLp_of_continuous hg).toLp g

private lemma smoothToL2_coeFn (g : ℝ → ℝ) (hg : Continuous g) :
    (smoothToL2 g hg : ℝ → ℝ) =ᵐ[mu01] g :=
  (memLp_of_continuous hg).coeFn_toLp

private lemma smoothToL2_congr {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x) : smoothToL2 f hf = smoothToL2 g hg := by
  apply Lp.ext
  filter_upwards [ae_restrict_mem measurableSet_Ioo, smoothToL2_coeFn f hf,
    smoothToL2_coeFn g hg] with x hx h1 h2
  rw [h1, h2, h x hx]

private lemma smoothToL2_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    smoothToL2 (fun x => f x + g x) (hf.add hg) = smoothToL2 f hf + smoothToL2 g hg := by
  apply Lp.ext
  filter_upwards [smoothToL2_coeFn (fun x => f x + g x) (hf.add hg),
    Lp.coeFn_add (smoothToL2 f hf) (smoothToL2 g hg),
    smoothToL2_coeFn f hf, smoothToL2_coeFn g hg] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]

private lemma smoothToL2_smul (c : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    smoothToL2 (fun x => c * f x) (continuous_const.mul hf) = c • smoothToL2 f hf := by
  apply Lp.ext
  filter_upwards [smoothToL2_coeFn (fun x => c * f x) (continuous_const.mul hf),
    Lp.coeFn_smul c (smoothToL2 f hf), smoothToL2_coeFn f hf] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

private lemma smoothToL2_zero :
    smoothToL2 (fun _ => (0 : ℝ)) continuous_const = 0 := by
  apply Lp.ext
  filter_upwards [smoothToL2_coeFn (fun _ => (0 : ℝ)) continuous_const,
    Lp.coeFn_zero ℝ 2 mu01] with x h1 h2
  rw [h1, h2, Pi.zero_apply]

private lemma integral_Ioo_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma inner_L2Ioo_eq_integral (u v : L2Ioo) :
    inner ℝ u v = ∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  rw [L2.inner_def]
  simp [mul_comm]

private lemma norm_sq_L2Ioo_eq_integral (u : L2Ioo) :
    ‖u‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, ((u : ℝ → ℝ) x) ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_L2Ioo_eq_integral] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  ring

private lemma inner_smoothToL2 (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (smoothToL2 f hf) (smoothToL2 g hg) = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [inner_L2Ioo_eq_integral, ← integral_Ioo_eq_intervalIntegral]
  refine integral_congr_ae ?_
  filter_upwards [smoothToL2_coeFn f hf, smoothToL2_coeFn g hg] with x h1 h2
  rw [h1, h2]

private lemma norm_sq_smoothToL2 (f : ℝ → ℝ) (hf : Continuous f) :
    ‖smoothToL2 f hf‖ ^ 2 = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  have h := inner_smoothToL2 f f hf hf
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

private noncomputable def smoothToSob (k : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : SobolevAmbient k :=
  WithLp.toLp 2 (fun i : Fin (k + 1) =>
    smoothToL2 (iteratedDeriv i.val f) (cont_iteratedDeriv hf i.val))

private lemma representsSmooth_smoothToSob (k : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    RepresentsSmooth k f (smoothToSob k f hf) := by
  intro i
  exact smoothToL2_coeFn (iteratedDeriv i.val f) (cont_iteratedDeriv hf i.val)

private lemma eq_of_representsSmooth {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {u : SobolevAmbient k} (hu : RepresentsSmooth k f u) :
    u = smoothToSob k f hf := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  exact (hu i).trans
    (smoothToL2_coeFn (iteratedDeriv i.val f) (cont_iteratedDeriv hf i.val)).symm

private lemma smoothToSob_add (k : ℕ) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    smoothToSob k (fun x => f x + g x) (hf.add hg) =
      smoothToSob k f hf + smoothToSob k g hg := by
  apply PiLp.ext
  intro i
  change smoothToL2 (iteratedDeriv i.val (f + g)) (cont_iteratedDeriv (hf.add hg) i.val) =
    smoothToL2 (iteratedDeriv i.val f) (cont_iteratedDeriv hf i.val) +
    smoothToL2 (iteratedDeriv i.val g) (cont_iteratedDeriv hg i.val)
  rw [← smoothToL2_add]
  refine smoothToL2_congr _ _ fun x _ => ?_
  exact iteratedDeriv_add (hf.contDiffAt.of_le (nat_le_top_withTop _))
    (hg.contDiffAt.of_le (nat_le_top_withTop _))

private lemma smoothToSob_smul (k : ℕ) (c : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    smoothToSob k (fun x => c * f x) (contDiff_const.mul hf) = c • smoothToSob k f hf := by
  apply PiLp.ext
  intro i
  change smoothToL2 (iteratedDeriv i.val (fun x => c * f x))
      (cont_iteratedDeriv (contDiff_const.mul hf) i.val) =
    c • smoothToL2 (iteratedDeriv i.val f) (cont_iteratedDeriv hf i.val)
  rw [← smoothToL2_smul]
  refine smoothToL2_congr _ _ fun x _ => ?_
  have hsm : (fun x => c * f x) = c • f := rfl
  rw [hsm, iteratedDeriv_const_smul (hf.contDiffAt.of_le (nat_le_top_withTop _))]
  simp

private lemma isWeakDeriv_of_hasDerivAt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, HasDerivAt f (g x) x) :
    IsWeakDeriv (smoothToL2 f hf) (smoothToL2 g hg) := by
  intro φ hφ hsupp
  have h0 : φ 0 = 0 := by
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hsupp (subset_tsupport φ (Function.mem_support.mpr hne))).1
  have h1 : φ 1 = 0 := by
    by_contra hne
    exact lt_irrefl (1 : ℝ) (hsupp (subset_tsupport φ (Function.mem_support.mpr hne))).2
  have hL : ∫ x in Ioo (0 : ℝ) 1, (smoothToL2 f hf : ℝ → ℝ) x * deriv φ x =
      ∫ x in (0 : ℝ)..1, f x * deriv φ x := by
    rw [← integral_Ioo_eq_intervalIntegral]
    refine integral_congr_ae ?_
    filter_upwards [smoothToL2_coeFn f hf] with x hx; rw [hx]
  have hR : ∫ x in Ioo (0 : ℝ) 1, (smoothToL2 g hg : ℝ → ℝ) x * φ x =
      ∫ x in (0 : ℝ)..1, g x * φ x := by
    rw [← integral_Ioo_eq_intervalIntegral]
    refine integral_congr_ae ?_
    filter_upwards [smoothToL2_coeFn g hg] with x hx; rw [hx]
  rw [hL, hR]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (fun x _ => hfg x)
    (fun x _ => hasDerivAt_of_cd hφ x)
    (hg.intervalIntegrable 0 1)
    ((cont_deriv_of_cd hφ).intervalIntegrable 0 1)
  rw [h0, h1, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  exact hibp

private lemma isSobolev_smoothToSob (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    IsSobolev k (smoothToSob k f hf) := by
  intro i
  refine isWeakDeriv_of_hasDerivAt (cont_iteratedDeriv hf i.castSucc.val)
    (cont_iteratedDeriv hf i.succ.val) fun x => ?_
  rw [show i.succ.val = i.castSucc.val + 1 from rfl, iteratedDeriv_succ]
  exact hasDerivAt_of_cd (cd_iteratedDeriv hf i.castSucc.val) x

private lemma norm_sq_sobolevAmbient {k : ℕ} (u : SobolevAmbient k) :
    ‖u‖ ^ 2 = ∑ i : Fin (k + 1), ‖u i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

private lemma inner_sobolevAmbient {k : ℕ} (u v : SobolevAmbient k) :
    inner ℝ u v = ∑ i : Fin (k + 1), inner ℝ (u i) (v i) := by
  rw [PiLp.inner_apply]

private lemma norm_sq_smoothToSob (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ‖smoothToSob k f hf‖ ^ 2 =
      ∑ i : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv i.val f x) ^ 2 := by
  rw [norm_sq_sobolevAmbient]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact norm_sq_smoothToL2 (iteratedDeriv i.val f) (cont_iteratedDeriv hf i.val)

private lemma inner_smoothToSob (k : ℕ) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    inner ℝ (smoothToSob k f hf) (smoothToSob k g hg) =
      ∑ i : Fin (k + 1), ∫ x in (0 : ℝ)..1,
        iteratedDeriv i.val f x * iteratedDeriv i.val g x := by
  rw [inner_sobolevAmbient]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  exact inner_smoothToL2 (iteratedDeriv i.val g) (iteratedDeriv i.val f)
    (cont_iteratedDeriv hg i.val) (cont_iteratedDeriv hf i.val) |>.trans
    (intervalIntegral.integral_congr fun x _ => mul_comm _ _)

private lemma isSobolev_add {k : ℕ} {u v : SobolevAmbient k}
    (hu : IsSobolev k u) (hv : IsSobolev k v) : IsSobolev k (u + v) := by
  intro i φ hφ hsupp
  have h1 := hu i φ hφ hsupp
  have h2 := hv i φ hφ hsupp
  have hint_u : Integrable (fun x => (u i.castSucc : ℝ → ℝ) x * deriv φ x) mu01 :=
    (Lp.memLp _).integrable_mul (memLp_of_continuous (cont_deriv_of_cd hφ))
  have hint_v : Integrable (fun x => (v i.castSucc : ℝ → ℝ) x * deriv φ x) mu01 :=
    (Lp.memLp _).integrable_mul (memLp_of_continuous (cont_deriv_of_cd hφ))
  have hint_u' : Integrable (fun x => (u i.succ : ℝ → ℝ) x * φ x) mu01 :=
    (Lp.memLp _).integrable_mul (memLp_of_continuous hφ.continuous)
  have hint_v' : Integrable (fun x => (v i.succ : ℝ → ℝ) x * φ x) mu01 :=
    (Lp.memLp _).integrable_mul (memLp_of_continuous hφ.continuous)
  have hL : ∫ x in Ioo (0 : ℝ) 1, ((u + v) i.castSucc : ℝ → ℝ) x * deriv φ x =
      (∫ x in Ioo (0 : ℝ) 1, (u i.castSucc : ℝ → ℝ) x * deriv φ x) +
      (∫ x in Ioo (0 : ℝ) 1, (v i.castSucc : ℝ → ℝ) x * deriv φ x) := by
    rw [← integral_add hint_u hint_v]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (u i.castSucc) (v i.castSucc)] with x hx
    change ((u i.castSucc + v i.castSucc : L2Ioo) : ℝ → ℝ) x * deriv φ x = _
    rw [hx, Pi.add_apply, add_mul]
  have hR : ∫ x in Ioo (0 : ℝ) 1, ((u + v) i.succ : ℝ → ℝ) x * φ x =
      (∫ x in Ioo (0 : ℝ) 1, (u i.succ : ℝ → ℝ) x * φ x) +
      (∫ x in Ioo (0 : ℝ) 1, (v i.succ : ℝ → ℝ) x * φ x) := by
    rw [← integral_add hint_u' hint_v']
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (u i.succ) (v i.succ)] with x hx
    change ((u i.succ + v i.succ : L2Ioo) : ℝ → ℝ) x * φ x = _
    rw [hx, Pi.add_apply, add_mul]
  rw [hL, hR, h1, h2]
  ring

private lemma isSobolev_smul {k : ℕ} (c : ℝ) {u : SobolevAmbient k}
    (hu : IsSobolev k u) : IsSobolev k (c • u) := by
  intro i φ hφ hsupp
  have h1 := hu i φ hφ hsupp
  have hL : ∫ x in Ioo (0 : ℝ) 1, ((c • u) i.castSucc : ℝ → ℝ) x * deriv φ x =
      c * ∫ x in Ioo (0 : ℝ) 1, (u i.castSucc : ℝ → ℝ) x * deriv φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (u i.castSucc)] with x hx
    change ((c • u i.castSucc : L2Ioo) : ℝ → ℝ) x * deriv φ x = _
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hR : ∫ x in Ioo (0 : ℝ) 1, ((c • u) i.succ : ℝ → ℝ) x * φ x =
      c * ∫ x in Ioo (0 : ℝ) 1, (u i.succ : ℝ → ℝ) x * φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (u i.succ)] with x hx
    change ((c • u i.succ : L2Ioo) : ℝ → ℝ) x * φ x = _
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hL, hR, h1]
  ring

private lemma isSobolev_zero (k : ℕ) : IsSobolev k 0 := by
  have h := isSobolev_smoothToSob k (fun _ => 0) contDiff_const
  convert h using 1
  apply PiLp.ext; intro i
  change (0 : L2Ioo) =
    smoothToL2 (iteratedDeriv i.val (fun _ => (0 : ℝ))) (cont_iteratedDeriv contDiff_const i.val)
  apply Lp.ext
  filter_upwards [Lp.coeFn_zero ℝ 2 mu01,
    smoothToL2_coeFn (iteratedDeriv i.val (fun _ => (0 : ℝ)))
      (cont_iteratedDeriv contDiff_const i.val)] with x h1 h2
  rw [h1, Pi.zero_apply, h2]
  simp

private lemma isSobolev_sub {k : ℕ} {u v : SobolevAmbient k}
    (hu : IsSobolev k u) (hv : IsSobolev k v) : IsSobolev k (u - v) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  exact isSobolev_add hu (isSobolev_smul (-1) hv)

/-! ### Smooth compactly supported approximation in L2((0, 1)) -/

private lemma exists_smooth_compact_approx_L2 (u : L2Ioo) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ),
      tsupport φ ⊆ Ioo (0 : ℝ) 1 ∧ ‖u - smoothToL2 φ hφ.continuous‖ < ε := by
  have : IsFiniteMeasure mu01 := mu01_isFinite
  have hsq_int : Integrable (fun x => ((u : ℝ → ℝ) x) ^ 2) mu01 := by
    have hm : MemLp (u : ℝ → ℝ) 2 mu01 := Lp.memLp u
    exact (hm.integrable_mul hm).congr (Eventually.of_forall fun x => (sq ((u : ℝ → ℝ) x)).symm)
  let badSet (n : ℕ) : Set ℝ := Ioo (0 : ℝ) 1 \ Icc (2 / ((n : ℝ) + 8)) (1 - 2 / ((n : ℝ) + 8))
  have hbad_meas (n : ℕ) : MeasurableSet (badSet n) :=
    measurableSet_Ioo.diff measurableSet_Icc
  have hbad_tendsto : Tendsto
      (fun n : ℕ => ∫ x, (badSet n).indicator (fun x => ((u : ℝ → ℝ) x) ^ 2) x ∂mu01)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂mu01 := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => ((u : ℝ → ℝ) x) ^ 2) ?_ hsq_int ?_ ?_
    · intro n
      exact hsq_int.aestronglyMeasurable.indicator (hbad_meas n)
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ badSet n
      · simp [hx]
      · simp [hx, sq_nonneg]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hpos1 : 0 < x := hx.1
      have hpos2 : 0 < 1 - x := sub_pos.mpr hx.2
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / min x (1 - x))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hmin_pos : 0 < min x (1 - x) := lt_min hpos1 hpos2
      have hdn : 2 / ((n : ℝ) + 8) < min x (1 - x) := by
        rw [div_lt_iff₀ (by positivity)]
        have : 2 / min x (1 - x) < (n : ℝ) + 8 := by
          have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have h2 := (div_lt_iff₀ hmin_pos).mp this
        linarith
      have hmem : x ∈ Icc (2 / ((n : ℝ) + 8)) (1 - 2 / ((n : ℝ) + 8)) :=
        ⟨le_of_lt (hdn.trans_le (min_le_left _ _)),
         by have := hdn.trans_le (min_le_right _ _); linarith⟩
      have hnb : x ∉ badSet n := fun h => h.2 hmem
      simp [hnb]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbad_tendsto) ((ε / 3) ^ 2) (by positivity)
  have htail_lt : ∫ x, (badSet N).indicator (fun x => ((u : ℝ → ℝ) x) ^ 2) x ∂mu01 <
      (ε / 3) ^ 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h1
    · exact h1
    · refine integral_nonneg fun x => ?_
      by_cases hx : x ∈ badSet N <;> simp [hx, sq_nonneg]
  set δ : ℝ := 1 / ((N : ℝ) + 8)
  have hδ_pos : 0 < δ := by positivity
  have hδ_small : 4 * δ < 1 := by
    simp only [δ]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  set K : Set ℝ := Icc (2 * δ) (1 - 2 * δ)
  have hK_sub : K ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbad_eq : badSet N = Ioo (0 : ℝ) 1 \ K := by
    simp [badSet, K, δ, div_eq_mul_inv]
  let uK : ℝ → ℝ := K.indicator (u : ℝ → ℝ)
  have huK_memLp_vol : MemLp uK 2 volume := by
    have hm0 : MemLp (u : ℝ → ℝ) 2 mu01 := Lp.memLp u
    have hm1 : MemLp (u : ℝ → ℝ) 2 (volume.restrict K) :=
      hm0.mono_measure (Measure.restrict_mono hK_sub le_rfl)
    exact (memLp_indicator_iff_restrict measurableSet_Icc).mpr hm1
  have heps3 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨g, _, heLp, hgc, _⟩ :=
    huK_memLp_vol.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) heps3.ne'
  let χ : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 - 2 * δ, 1 / 2 - δ, by linarith, by linarith⟩
  let g1 : ℝ → ℝ := fun x => χ x * g x
  have hg1_cont : Continuous g1 := χ.continuous.mul hgc
  have hg1_supp : Function.support g1 ⊆ Ioo δ (1 - δ) := by
    intro x hx
    have hχ : χ x ≠ 0 := fun h0 => hx (by simp [g1, h0])
    have hlt : dist x (1 / 2 : ℝ) < χ.rOut := by
      by_contra hge
      exact hχ (χ.zero_of_le_dist (not_lt.mp hge))
    rw [Real.dist_eq, abs_lt] at hlt
    change -(1 / 2 - δ) < x - 1 / 2 ∧ x - 1 / 2 < 1 / 2 - δ at hlt
    constructor <;> linarith [hlt.1, hlt.2]
  have hg1_comp : HasCompactSupport g1 :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := δ) (b := 1 - δ))
      (hg1_supp.trans Ioo_subset_Icc_self)
  have hg1_uc : UniformContinuous g1 := hg1_comp.uniformContinuous_of_continuous hg1_cont
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.uniformContinuous_iff.mp hg1_uc (ε / 6) (by positivity)
  set r : ℝ := min (δ / 2) r0
  have hr_pos : 0 < r := lt_min (by linarith) hr0_pos
  obtain ⟨φ, hφ_cd, hφ_dist⟩ :=
    hg1_cont.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hr_pos
  have hφ_supp : Function.support φ ⊆ Ioo (δ / 2) (1 - δ / 2) := by
    intro a ha
    by_contra hna
    have hga : g1 a = 0 := by
      by_contra hne
      have hm := hg1_supp (Function.mem_support.mpr hne)
      exact hna ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hzero : ∀ x ∈ Metric.ball a r, dist (g1 x) (g1 a) ≤ 0 := by
      intro x hx
      have hgx : g1 x = 0 := by
        by_contra hne
        have hm := hg1_supp (Function.mem_support.mpr hne)
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have hxr : |x - a| < δ / 2 := hx.trans_le (min_le_left _ _)
        rw [abs_lt] at hxr
        exact hna ⟨by linarith [hm.1, hxr.1], by linarith [hm.2, hxr.2]⟩
      simp [hgx, hga]
    have hd0 := hφ_dist a 0 hzero
    rw [hga, dist_zero_right, norm_le_zero_iff] at hd0
    exact ha hd0
  have hφ_tsupp : tsupport φ ⊆ Ioo (0 : ℝ) 1 := by
    have hcl : tsupport φ ⊆ Icc (δ / 2) (1 - δ / 2) :=
      closure_minimal (hφ_supp.trans Ioo_subset_Icc_self) isClosed_Icc
    exact hcl.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hφ_unif : ∀ a : ℝ, |φ a - g1 a| ≤ ε / 6 := by
    intro a
    have h := hφ_dist a (ε / 6) fun x hx =>
      (hr0 ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _))).le
    rwa [Real.dist_eq] at h
  refine ⟨φ, hφ_cd, hφ_tsupp, ?_⟩
  have huK_memLp_01 : MemLp uK 2 mu01 := huK_memLp_vol.mono_measure Measure.restrict_le_self
  let uKL2 : L2Ioo := huK_memLp_01.toLp uK
  let g1L2 : L2Ioo := smoothToL2 g1 hg1_cont
  let φL2 : L2Ioo := smoothToL2 φ hφ_cd.continuous
  have htri : ‖u - φL2‖ ≤ ‖u - uKL2‖ + ‖uKL2 - g1L2‖ + ‖g1L2 - φL2‖ := by
    calc ‖u - φL2‖ = ‖(u - uKL2) + (uKL2 - g1L2) + (g1L2 - φL2)‖ := by abel_nf
      _ ≤ ‖(u - uKL2) + (uKL2 - g1L2)‖ + ‖g1L2 - φL2‖ := norm_add_le _ _
      _ ≤ ‖u - uKL2‖ + ‖uKL2 - g1L2‖ + ‖g1L2 - φL2‖ := by
        linarith [norm_add_le (u - uKL2) (uKL2 - g1L2)]
  have hb1 : ‖u - uKL2‖ < ε / 3 := by
    have hsq : ‖u - uKL2‖ ^ 2 < (ε / 3) ^ 2 := by
      rw [norm_sq_L2Ioo_eq_integral]
      have heq : ∫ x in Ioo (0 : ℝ) 1, ((u - uKL2 : L2Ioo) : ℝ → ℝ) x ^ 2 =
          ∫ x, (badSet N).indicator (fun x => ((u : ℝ → ℝ) x) ^ 2) x ∂mu01 := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, Lp.coeFn_sub u uKL2,
          huK_memLp_01.coeFn_toLp] with x hx hsub huK
        rw [hsub, Pi.sub_apply, huK, hbad_eq]
        by_cases hxK : x ∈ K
        · simp [uK, hxK]
        · simp [uK, hxK, hx]
      rw [heq]
      exact htail_lt
    nlinarith [norm_nonneg (u - uKL2)]
  have hb2 : ‖uKL2 - g1L2‖ ≤ ε / 3 := by
    have hpt : ∀ x : ℝ, |uK x - g1 x| ≤ |uK x - g x| := by
      intro x
      by_cases hxK : x ∈ K
      · have hχ1 : χ x = 1 := by
          apply χ.one_of_mem_closedBall
          rw [Real.closedBall_eq_Icc]
          change x ∈ Icc (1 / 2 - (1 / 2 - 2 * δ)) (1 / 2 + (1 / 2 - 2 * δ))
          constructor <;> linarith [hxK.1, hxK.2]
        simp [g1, hχ1]
      · have hu0 : uK x = 0 := Set.indicator_of_notMem hxK _
        rw [hu0, zero_sub, zero_sub, abs_neg, abs_neg, abs_mul, abs_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
    have hle_eLp : eLpNorm (fun x => uK x - g1 x) 2 mu01 ≤ eLpNorm (uK - g) 2 volume := by
      calc eLpNorm (fun x => uK x - g1 x) 2 mu01
          ≤ eLpNorm (fun x => uK x - g1 x) 2 volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ eLpNorm (uK - g) 2 volume :=
            eLpNorm_mono fun x => by simpa [Real.norm_eq_abs, Pi.sub_apply] using hpt x
    have hnorm_eq : ENNReal.ofReal ‖uKL2 - g1L2‖ = eLpNorm (fun x => uK x - g1 x) 2 mu01 := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub uKL2 g1L2, huK_memLp_01.coeFn_toLp,
        smoothToL2_coeFn g1 hg1_cont] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hle_enn : ENNReal.ofReal ‖uKL2 - g1L2‖ ≤ ENNReal.ofReal (ε / 3) := by
      rw [hnorm_eq]
      exact hle_eLp.trans (by simpa [eLpNorm_sub_comm] using heLp)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hb3 : ‖g1L2 - φL2‖ ≤ ε / 6 := by
    have hsq : ‖g1L2 - φL2‖ ^ 2 ≤ (ε / 6) ^ 2 := by
      rw [norm_sq_L2Ioo_eq_integral]
      have heq : ∫ x in Ioo (0 : ℝ) 1, ((g1L2 - φL2 : L2Ioo) : ℝ → ℝ) x ^ 2 =
          ∫ x in Ioo (0 : ℝ) 1, (g1 x - φ x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub g1L2 φL2, smoothToL2_coeFn g1 hg1_cont,
          smoothToL2_coeFn φ hφ_cd.continuous] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [heq]
      have hle_int : ∫ x in Ioo (0 : ℝ) 1, (g1 x - φ x) ^ 2 ≤
          ∫ _x in Ioo (0 : ℝ) 1, (ε / 6) ^ 2 := by
        refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
        · filter_upwards with x using sq_nonneg _
        · filter_upwards with x
          have h1 := hφ_unif x
          rw [abs_sub_comm] at h1
          exact sq_le_sq' (by linarith [abs_le.mp h1]) (abs_le.mp h1).2
      simpa [mu01, Real.volume_Ioo] using hle_int
    nlinarith [norm_nonneg (g1L2 - φL2)]
  linarith

/-- Du Bois-Reymond lemma: an L²((0, 1)) function orthogonal to C_c^∞((0, 1)) vanishes. -/
private lemma eq_zero_of_integral_mul_smooth_eq_zero (u : L2Ioo)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * φ x = 0) : u = 0 := by
  by_contra hne
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
  obtain ⟨φ, hφ_cd, hφ_supp, happrox⟩ := exists_smooth_compact_approx_L2 u (half_pos hpos)
  have horth : inner ℝ u (smoothToL2 φ hφ_cd.continuous) = 0 := by
    rw [inner_L2Ioo_eq_integral]
    have heq : ∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * (smoothToL2 φ hφ_cd.continuous : ℝ → ℝ) x =
        ∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [smoothToL2_coeFn φ hφ_cd.continuous] with x hx; rw [hx]
    rw [heq]
    exact h φ hφ_cd hφ_supp
  have hsq : ‖u‖ ^ 2 ≤ ‖u‖ * ‖u - smoothToL2 φ hφ_cd.continuous‖ := by
    calc ‖u‖ ^ 2 = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
      _ = inner ℝ u (u - smoothToL2 φ hφ_cd.continuous) := by
          rw [inner_sub_right, horth, sub_zero]
      _ ≤ ‖u‖ * ‖u - smoothToL2 φ hφ_cd.continuous‖ := real_inner_le_norm _ _
  have hlt : ‖u‖ * ‖u - smoothToL2 φ hφ_cd.continuous‖ < ‖u‖ * (‖u‖ / 2) :=
    mul_lt_mul_of_pos_left happrox hpos
  nlinarith

/-- Smooth antiderivative of a smooth function. -/
private lemma contDiff_integral_zero {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ t in (0 : ℝ)..x, g t) := by
  have hderiv : ∀ x, HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, g t) (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 0 x)
      (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuous.continuousAt
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) + 1) (fun x => ∫ t in (0 : ℝ)..x, g t) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (hderiv x).differentiableAt, by simp, ?_⟩
    have heq : deriv (fun y => ∫ t in (0 : ℝ)..y, g t) = g := funext fun x => (hderiv x).deriv
    rw [heq]
    exact hg
  simpa using h1

/-- If `IsWeakDeriv u 0`, then `u` is constant a.e. on `(0, 1)`. -/
private lemma isWeakDeriv_zero_iff_const (u : L2Ioo) (hu : IsWeakDeriv u 0) :
    ∃ c : ℝ, u = smoothToL2 (fun _ => c) continuous_const := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hb_int_pos : 0 < ∫ x in (0 : ℝ)..1, b x := by
    have hge : ∫ _x in (3 / 8 : ℝ)..(5 / 8 : ℝ), (1 : ℝ) ≤ ∫ x in (0 : ℝ)..1, b x := by
      have h1 : ∫ _x in (3 / 8 : ℝ)..(5 / 8 : ℝ), (1 : ℝ) =
          ∫ x in (3 / 8 : ℝ)..(5 / 8 : ℝ), b x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8)] at hx
        symm; apply b.one_of_mem_closedBall
        rw [Real.closedBall_eq_Icc]
        change x ∈ Icc (1 / 2 - 1 / 8) (1 / 2 + 1 / 8)
        constructor <;> linarith [hx.1, hx.2]
      rw [h1, intervalIntegral.integral_of_le (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine setIntegral_mono_set b.continuous.integrableOn_Ioc
        (Eventually.of_forall fun _ => b.nonneg)
        (Eventually.of_forall (Ioc_subset_Ioc (by norm_num) (by norm_num)))
    have hval : ∫ _x in (3 / 8 : ℝ)..(5 / 8 : ℝ), (1 : ℝ) = 1 / 4 := by norm_num
    linarith
  let η : ℝ → ℝ := fun x => (∫ t in (0 : ℝ)..1, b t)⁻¹ * b x
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_const.mul b.contDiff
  have hη_supp : Function.support η ⊆ Ioo (1 / 4 : ℝ) (3 / 4) := by
    intro x hx
    have hbx : b x ≠ 0 := fun h0 => hx (by simp [η, h0])
    have hlt : dist x (1 / 2 : ℝ) < b.rOut := by
      by_contra hge; exact hbx (b.zero_of_le_dist (not_lt.mp hge))
    rw [Real.dist_eq, abs_lt] at hlt
    change -(1 / 4 : ℝ) < x - 1 / 2 ∧ x - 1 / 2 < 1 / 4 at hlt
    constructor <;> linarith [hlt.1, hlt.2]
  have hη_int : ∫ x in (0 : ℝ)..1, η x = 1 := by
    simp only [η, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hb_int_pos.ne'
  set c : ℝ := ∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * η x
  refine ⟨c, ?_⟩
  have hsub : u - smoothToL2 (fun _ => c) continuous_const = 0 := by
    apply eq_zero_of_integral_mul_smooth_eq_zero
    intro ψ hψ_cd hψ_supp
    set m : ℝ := ∫ x in (0 : ℝ)..1, ψ x
    let g : ℝ → ℝ := fun x => ψ x - m * η x
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hψ_cd.sub (contDiff_const.mul hη_cd)
    have hg_int : ∫ x in (0 : ℝ)..1, g x = 0 := by
      have h1 := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 1) (μ := volume)
        (f := ψ) (g := fun x => m * η x)
        (hψ_cd.continuous.intervalIntegrable 0 1)
        ((continuous_const.mul hη_cd.continuous).intervalIntegrable 0 1)
      have h2 : ∫ x in (0 : ℝ)..1, m * η x = m := by
        rw [intervalIntegral.integral_const_mul, hη_int, mul_one]
      show ∫ x in (0 : ℝ)..1, (ψ x - m * η x) = 0
      rw [h1, h2, sub_self]
    -- Find compact subinterval [a', b'] ⊆ (0, 1) containing support g
    have hex_ab : ∃ a' b' : ℝ, 0 < a' ∧ a' < b' ∧ b' < 1 ∧ Function.support g ⊆ Icc a' b' := by
      by_cases hne : (tsupport ψ).Nonempty
      · have hcomp : IsCompact (tsupport ψ) :=
          isCompact_Icc.of_isClosed_subset isClosed_closure (hψ_supp.trans Ioo_subset_Icc_self)
        obtain ⟨a, ha_mem, ha_min⟩ := hcomp.exists_isMinOn hne continuousOn_id
        obtain ⟨b0, hb_mem, hb_max⟩ := hcomp.exists_isMaxOn hne continuousOn_id
        have ha_Ioo := hψ_supp ha_mem
        have hb_Ioo := hψ_supp hb_mem
        refine ⟨min a (1 / 4), max b0 (3 / 4), lt_min ha_Ioo.1 (by norm_num), ?_,
          max_lt hb_Ioo.2 (by norm_num), ?_⟩
        · exact (min_le_right a (1 / 4)).trans_lt (by linarith [le_max_right b0 (3 / 4)])
        · intro x hx
          by_cases hψx : ψ x ≠ 0
          · have hxt : x ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr hψx)
            exact ⟨(min_le_left _ _).trans (ha_min hxt), (hb_max hxt).trans (le_max_left _ _)⟩
          · push Not at hψx
            have hηx : η x ≠ 0 := by
              intro h0; exact hx (by simp [g, hψx, h0])
            have hxm := hη_supp (Function.mem_support.mpr hηx)
            exact ⟨(min_le_right _ _).trans hxm.1.le, hxm.2.le.trans (le_max_right _ _)⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
        intro x hx
        have hψx : ψ x = 0 := by
          by_contra h0
          have hmem : x ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr h0)
          rw [hne] at hmem; exact hmem
        have hηx : η x ≠ 0 := fun h0 => hx (by simp [g, hψx, h0])
        exact Ioo_subset_Icc_self (hη_supp (Function.mem_support.mpr hηx))
    obtain ⟨a', b', ha'_pos, hab', hb'_lt, hg_supp⟩ := hex_ab
    let φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_integral_zero hg_cd
    have hφ_deriv : deriv φ = g := funext fun x =>
      (intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable 0 x)
        (hg_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
        hg_cd.continuous.continuousAt).deriv
    have hφ_supp : Function.support φ ⊆ Icc a' b' := by
      intro x hx
      constructor
      · by_contra hlt
        push Not at hlt
        apply hx
        show ∫ t in (0 : ℝ)..x, g t = 0
        have h0 : ∀ t ∈ uIcc (0 : ℝ) x, g t = 0 := by
          intro t ht
          by_contra hgt
          have htm := hg_supp (Function.mem_support.mpr hgt)
          have hle : t ≤ max 0 x := (mem_uIcc.mp ht).elim (fun h => h.2.trans (le_max_right _ _))
            (fun h => h.2.trans (le_max_left _ _))
          have hmax : max 0 x < a' := max_lt ha'_pos hlt
          linarith [htm.1]
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
      · by_contra hgt
        push Not at hgt
        apply hx
        show ∫ t in (0 : ℝ)..x, g t = 0
        have hsplit : ∫ t in (0 : ℝ)..x, g t =
            (∫ t in (0 : ℝ)..1, g t) + ∫ t in (1 : ℝ)..x, g t :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hg_cd.continuous.intervalIntegrable 0 1)
            (hg_cd.continuous.intervalIntegrable 1 x)).symm
        rw [hsplit, hg_int, zero_add]
        have h0 : ∀ t ∈ uIcc (1 : ℝ) x, g t = 0 := by
          intro t ht
          by_contra hgt'
          have htm := hg_supp (Function.mem_support.mpr hgt')
          have hge : min 1 x ≤ t := (mem_uIcc.mp ht).elim (fun h => (min_le_left _ _).trans h.1)
            (fun h => (min_le_right _ _).trans h.1)
          have hmin : b' < min 1 x := lt_min hb'_lt hgt
          linarith [htm.2]
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hφ_tsupp : tsupport φ ⊆ Ioo (0 : ℝ) 1 :=
      (closure_minimal hφ_supp isClosed_Icc).trans fun x hx =>
        ⟨lt_of_lt_of_le ha'_pos hx.1, lt_of_le_of_lt hx.2 hb'_lt⟩
    have hweak := hu φ hφ_cd hφ_tsupp
    have hrhs0 : ∫ x in Ioo (0 : ℝ) 1, ((0 : L2Ioo) : ℝ → ℝ) x * φ x = 0 := by
      have : ∫ x in Ioo (0 : ℝ) 1, ((0 : L2Ioo) : ℝ → ℝ) x * φ x =
          ∫ _x in Ioo (0 : ℝ) 1, (0 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 mu01] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [this]; simp
    rw [hrhs0, neg_zero, hφ_deriv] at hweak
    have hint1 : Integrable (fun x => (u : ℝ → ℝ) x * ψ x) mu01 :=
      (Lp.memLp u).integrable_mul (memLp_of_continuous hψ_cd.continuous)
    have hint2 : Integrable (fun x => (u : ℝ → ℝ) x * (m * η x)) mu01 :=
      (Lp.memLp u).integrable_mul (memLp_of_continuous (continuous_const.mul hη_cd.continuous))
    have hweak2 : ∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * ψ x = c * m := by
      have hsub_int : ∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * g x =
          (∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * ψ x) -
          (∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * (m * η x)) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [g]; ring
      have hcm : ∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * (m * η x) = c * m := by
        have : ∀ x, (u : ℝ → ℝ) x * (m * η x) = m * ((u : ℝ → ℝ) x * η x) := fun x => by ring
        simp_rw [this]
        rw [integral_const_mul]
        ring
      linarith
    have hsub_eq : ∫ x in Ioo (0 : ℝ) 1,
        ((u - smoothToL2 (fun _ => c) continuous_const : L2Ioo) : ℝ → ℝ) x * ψ x =
        (∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * ψ x) - c * m := by
      have hint_c : Integrable (fun x => c * ψ x) mu01 :=
        (memLp_of_continuous continuous_const).integrable_mul
          (memLp_of_continuous hψ_cd.continuous)
      have h1 : ∫ x in Ioo (0 : ℝ) 1,
          ((u - smoothToL2 (fun _ => c) continuous_const : L2Ioo) : ℝ → ℝ) x * ψ x =
          ∫ x in Ioo (0 : ℝ) 1, ((u : ℝ → ℝ) x * ψ x - c * ψ x) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u (smoothToL2 (fun _ => c) continuous_const),
          smoothToL2_coeFn (fun _ => c) continuous_const] with x hsub hc
        rw [hsub, Pi.sub_apply, hc, sub_mul]
      have hm : ∫ x in Ioo (0 : ℝ) 1, ψ x = m := integral_Ioo_eq_intervalIntegral ψ
      rw [h1, integral_sub hint1 hint_c, integral_const_mul, hm]
    linarith
  exact sub_eq_zero.mp hsub

/-- Antiderivative of an L²((0, 1)) function is continuous and has weak derivative `v`. -/
private lemma isWeakDeriv_antideriv (v : L2Ioo) :
    let vExt : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (v : ℝ → ℝ)
    let V : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, vExt t
    ∃ hV : Continuous V, IsWeakDeriv (smoothToL2 V hV) v := by
  intro vExt V
  have : IsFiniteMeasure mu01 := mu01_isFinite
  have hv_int_mu : Integrable (v : ℝ → ℝ) mu01 := (Lp.memLp v).integrable one_le_two
  have hvExt_int : Integrable vExt volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hv_int_mu
  have hV : Continuous V :=
    intervalIntegral.continuous_primitive (fun a b => hvExt_int.intervalIntegrable) 0
  refine ⟨hV, ?_⟩
  intro φ hφ_cd hφ_tsupp
  have hφ1 : φ 1 = 0 := by
    by_contra hne
    exact lt_irrefl (1 : ℝ) (hφ_tsupp (subset_tsupport φ (Function.mem_support.mpr hne))).2
  -- For every t ∈ (0, 1): - φ t = ∫ x in Ioo t 1, deriv φ x
  have hφ_ftc : ∀ t ∈ Ioo (0 : ℝ) 1, - φ t = ∫ x in Ioo t 1, deriv φ x := by
    intro t ht
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := 1)
      (fun x _ => hasDerivAt_of_cd hφ_cd x) ((cont_deriv_of_cd hφ_cd).intervalIntegrable t 1)
    rw [hφ1, zero_sub] at h
    rw [← h, intervalIntegral.integral_of_le ht.2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  -- For every x ∈ (0, 1): V x = ∫ t in Ioo 0 x, v t
  have hV_eq : ∀ x ∈ Ioo (0 : ℝ) 1, V x = ∫ t in Ioo (0 : ℝ) x, (v : ℝ → ℝ) t := by
    intro x hx
    show ∫ t in (0 : ℝ)..x, vExt t = ∫ t in Ioo (0 : ℝ) x, (v : ℝ → ℝ) t
    rw [intervalIntegral.integral_of_le hx.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    exact Set.indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht.1, ht.2.trans hx.2⟩) _
  -- Fubini on Ioo 0 1 × Ioo 0 1 with F t x = indicator {t < x} (v t * deriv φ x)
  let F : ℝ → ℝ → ℝ := fun t x =>
    ({p : ℝ × ℝ | p.1 < p.2}).indicator (fun p => (v : ℝ → ℝ) p.1 * deriv φ p.2) (t, x)
  have hF_int : Integrable (Function.uncurry F) (mu01.prod mu01) := by
    have hprod : Integrable (fun p : ℝ × ℝ => (v : ℝ → ℝ) p.1 * deriv φ p.2) (mu01.prod mu01) :=
      hv_int_mu.mul_prod ((memLp_of_continuous (cont_deriv_of_cd hφ_cd)).integrable one_le_two)
    exact hprod.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hswap := MeasureTheory.integral_integral_swap hF_int
  -- Compute LHS of hswap: ∫ t in Ioo 0 1, v t * (- φ t) = - ∫ t in Ioo 0 1, v t * φ t
  have hLHS : ∫ t, (∫ x, F t x ∂mu01) ∂mu01 = - ∫ t in Ioo (0 : ℝ) 1, (v : ℝ → ℝ) t * φ t := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hinner : ∫ x, F t x ∂mu01 = (v : ℝ → ℝ) t * ∫ x in Ioo t 1, deriv φ x := by
      have heq1 : ∫ x, F t x ∂mu01 =
          ∫ x in Ioo (0 : ℝ) 1, (Ioi t).indicator (fun x => (v : ℝ → ℝ) t * deriv φ x) x := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
        by_cases htx : t < x <;> simp [F, htx]
      rw [heq1, setIntegral_indicator measurableSet_Ioi,
        show Ioo (0 : ℝ) 1 ∩ Ioi t = Ioo t 1 by
          ext x; constructor
          · rintro ⟨⟨_, hx1⟩, htx⟩; exact ⟨htx, hx1⟩
          · rintro ⟨htx, hx1⟩; exact ⟨⟨ht.1.trans htx, hx1⟩, htx⟩,
        integral_const_mul]
    rw [hinner, ← hφ_ftc t ht]; ring
  -- Compute RHS of hswap: ∫ x in Ioo 0 1, V x * deriv φ x
  have hRHS : ∫ x, (∫ t, F t x ∂mu01) ∂mu01 =
      ∫ x in Ioo (0 : ℝ) 1, (smoothToL2 V hV : ℝ → ℝ) x * deriv φ x := by
    have h1 : ∫ x in Ioo (0 : ℝ) 1, (smoothToL2 V hV : ℝ → ℝ) x * deriv φ x =
        ∫ x in Ioo (0 : ℝ) 1, V x * deriv φ x := by
      refine integral_congr_ae ?_
      filter_upwards [smoothToL2_coeFn V hV] with x hx; rw [hx]
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hinner : ∫ t, F t x ∂mu01 = (∫ t in Ioo (0 : ℝ) x, (v : ℝ → ℝ) t) * deriv φ x := by
      have heq1 : ∫ t, F t x ∂mu01 =
          ∫ t in Ioo (0 : ℝ) 1, (Iio x).indicator (fun t => (v : ℝ → ℝ) t * deriv φ x) t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
        by_cases htx : t < x <;> simp [F, htx]
      rw [heq1, setIntegral_indicator measurableSet_Iio,
        show Ioo (0 : ℝ) 1 ∩ Iio x = Ioo (0 : ℝ) x by
          ext t; constructor
          · rintro ⟨⟨ht0, _⟩, htx⟩; exact ⟨ht0, htx⟩
          · rintro ⟨ht0, htx⟩; exact ⟨⟨ht0, htx.trans hx.2⟩, htx⟩,
        integral_mul_const]
    rw [hinner, hV_eq x hx]
  rw [← hRHS, ← hswap, hLHS]

/-- Every Sobolev function in `H^k((0, 1))` can be approximated arbitrarily closely in `H^k` norm
by smooth functions `f : ℝ → ℝ`. -/
private lemma exists_smooth_approx_sobolev :
    ∀ (k : ℕ) (w : SobolevAmbient k), IsSobolev k w → ∀ ε : ℝ, 0 < ε →
      ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f), ‖w - smoothToSob k f hf‖ < ε := by
  intro k
  induction k with
  | zero =>
    intro w _ ε hε
    obtain ⟨φ, hφ, _, happrox⟩ := exists_smooth_compact_approx_L2 (w 0) hε
    refine ⟨φ, hφ, ?_⟩
    have hsq : ‖w - smoothToSob 0 φ hφ‖ ^ 2 = ‖w 0 - smoothToL2 φ hφ.continuous‖ ^ 2 := by
      rw [norm_sq_sobolevAmbient, Fin.sum_univ_one]
      change ‖w 0 - smoothToL2 (iteratedDeriv 0 φ) (cont_iteratedDeriv hφ 0)‖ ^ 2 = _
      have heq : smoothToL2 (iteratedDeriv 0 φ) (cont_iteratedDeriv hφ 0) =
          smoothToL2 φ hφ.continuous :=
        smoothToL2_congr _ _ fun x _ => congr_fun iteratedDeriv_zero x
      rw [heq]
    have hnn1 : 0 ≤ ‖w - smoothToSob 0 φ hφ‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖w 0 - smoothToL2 φ hφ.continuous‖ := norm_nonneg _
    nlinarith
  | succ k ih =>
    intro w hw ε hε
    -- Restrict to derivatives 1..k+1 as an element w' of H^k((0, 1))
    let w' : SobolevAmbient k := WithLp.toLp 2 (fun i : Fin (k + 1) => w i.succ)
    have hw' : IsSobolev k w' := fun i => hw i.succ
    obtain ⟨g, hg, happrox'⟩ := ih w' hw' (ε / 2) (half_pos hε)
    -- Express w 0 = c + ∫_0^x (w 1) using antiderivative + constant lemma
    obtain ⟨hV, hV_weak⟩ := isWeakDeriv_antideriv (w 1)
    let vExt : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (w 1 : ℝ → ℝ)
    let V : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, vExt t
    have hdiff_weak : IsWeakDeriv (w 0 - smoothToL2 V hV) 0 := by
      intro φ hφ_cd hφ_tsupp
      have h1 := hw 0 φ hφ_cd hφ_tsupp
      have h2 := hV_weak φ hφ_cd hφ_tsupp
      have hint1 : Integrable (fun x => (w 0 : ℝ → ℝ) x * deriv φ x) mu01 :=
        (Lp.memLp _).integrable_mul (memLp_of_continuous (cont_deriv_of_cd hφ_cd))
      have hint2 : Integrable (fun x => (smoothToL2 V hV : ℝ → ℝ) x * deriv φ x) mu01 :=
        (Lp.memLp _).integrable_mul (memLp_of_continuous (cont_deriv_of_cd hφ_cd))
      have hL : ∫ x in Ioo (0 : ℝ) 1, ((w 0 - smoothToL2 V hV : L2Ioo) : ℝ → ℝ) x * deriv φ x =
          (∫ x in Ioo (0 : ℝ) 1, (w 0 : ℝ → ℝ) x * deriv φ x) -
          (∫ x in Ioo (0 : ℝ) 1, (smoothToL2 V hV : ℝ → ℝ) x * deriv φ x) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (w 0) (smoothToL2 V hV)] with x hx
        rw [hx, Pi.sub_apply, sub_mul]
      have hR : ∫ x in Ioo (0 : ℝ) 1, ((0 : L2Ioo) : ℝ → ℝ) x * φ x = 0 := by
        have : ∫ x in Ioo (0 : ℝ) 1, ((0 : L2Ioo) : ℝ → ℝ) x * φ x =
            ∫ _x in Ioo (0 : ℝ) 1, (0 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_zero ℝ 2 mu01] with x hx
          rw [hx, Pi.zero_apply, zero_mul]
        rw [this]; simp
      have h1' : ∫ x in Ioo (0 : ℝ) 1, (w 0 : ℝ → ℝ) x * deriv φ x =
          - ∫ x in Ioo (0 : ℝ) 1, (w 1 : ℝ → ℝ) x * φ x := h1
      have h2' : ∫ x in Ioo (0 : ℝ) 1, (smoothToL2 V hV : ℝ → ℝ) x * deriv φ x =
          - ∫ x in Ioo (0 : ℝ) 1, (w 1 : ℝ → ℝ) x * φ x := h2
      rw [hL, h1', h2', sub_self, hR, neg_zero]
    obtain ⟨c, hc⟩ := isWeakDeriv_zero_iff_const (w 0 - smoothToL2 V hV) hdiff_weak
    let f : ℝ → ℝ := fun x => c + ∫ t in (0 : ℝ)..x, g t
    have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.add (contDiff_integral_zero hg)
    have hf_deriv : deriv f = g := funext fun x => by
      have hd := (intervalIntegral.integral_hasDerivAt_right
        (hg.continuous.intervalIntegrable 0 x)
        (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
        hg.continuous.continuousAt).const_add c
      exact hd.deriv
    have hf_iter : ∀ j : ℕ, iteratedDeriv (j + 1) f = iteratedDeriv j g := fun j => by
      rw [iteratedDeriv_succ', hf_deriv]
    -- Bound ‖w 0 - f‖_{L²} ≤ ‖w 1 - g‖_{L²}
    have h0_bound : ‖w 0 - smoothToL2 f hf.continuous‖ ≤ ‖w 1 - smoothToL2 g hg.continuous‖ := by
      have : IsFiniteMeasure mu01 := mu01_isFinite
      have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
          |c + V x - f x| ≤ ‖w 1 - smoothToL2 g hg.continuous‖ := by
        intro x hx
        have heq_sub : c + V x - f x =
            ∫ t in Ioo (0 : ℝ) x, ((w 1 - smoothToL2 g hg.continuous : L2Ioo) : ℝ → ℝ) t := by
          have hVx : V x = ∫ t in Ioo (0 : ℝ) x, (w 1 : ℝ → ℝ) t := by
            show ∫ t in (0 : ℝ)..x, vExt t = ∫ t in Ioo (0 : ℝ) x, (w 1 : ℝ → ℝ) t
            rw [intervalIntegral.integral_of_le hx.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht =>
              Set.indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht.1, ht.2.trans hx.2⟩) _
          have hgx : ∫ t in (0 : ℝ)..x, g t =
              ∫ t in Ioo (0 : ℝ) x, (smoothToL2 g hg.continuous : ℝ → ℝ) t := by
            rw [intervalIntegral.integral_of_le hx.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
            refine integral_congr_ae ?_
            have hsub : Ioo (0 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
            filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
              (smoothToL2_coeFn g hg.continuous)] with t ht
            exact ht.symm
          have hsub : Ioo (0 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
          have hi1 : Integrable (w 1 : ℝ → ℝ) (volume.restrict (Ioo (0 : ℝ) x)) :=
            ((Lp.memLp (w 1)).integrable one_le_two).mono_measure
              (Measure.restrict_mono hsub le_rfl)
          have hi2 : Integrable (smoothToL2 g hg.continuous : ℝ → ℝ)
              (volume.restrict (Ioo (0 : ℝ) x)) :=
            ((Lp.memLp _).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)
          have hadd_eq : c + V x - f x = V x - ∫ t in (0 : ℝ)..x, g t := by simp only [f]; ring
          rw [hadd_eq, hVx, hgx, ← integral_sub hi1 hi2]
          refine integral_congr_ae ?_
          filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
            (Lp.coeFn_sub (w 1) (smoothToL2 g hg.continuous))] with t ht
          rw [ht, Pi.sub_apply]
        rw [heq_sub]
        let d : L2Ioo := w 1 - smoothToL2 g hg.continuous
        have hsub : Ioo (0 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
        have hle1 : |∫ t in Ioo (0 : ℝ) x, (d : ℝ → ℝ) t| ≤
          ∫ t in Ioo (0 : ℝ) 1, |(d : ℝ → ℝ) t| := by
          calc |∫ t in Ioo (0 : ℝ) x, (d : ℝ → ℝ) t|
              ≤ ∫ t in Ioo (0 : ℝ) x, |(d : ℝ → ℝ) t| := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun t => (d : ℝ → ℝ) t)
            _ ≤ ∫ t in Ioo (0 : ℝ) 1, |(d : ℝ → ℝ) t| :=
                setIntegral_mono_set ((Lp.memLp d).integrable one_le_two).abs
                  (Eventually.of_forall fun _ => abs_nonneg _)
                  (Eventually.of_forall hsub)
        -- Cauchy-Schwarz: ∫_0^1 |d| ≤ ‖d‖
        have hcs : ∫ t in Ioo (0 : ℝ) 1, |(d : ℝ → ℝ) t| ≤ ‖d‖ := by
          have habs_memLp : MemLp (fun t => |(d : ℝ → ℝ) t|) 2 mu01 := (Lp.memLp d).abs
          let dabs : L2Ioo := habs_memLp.toLp (fun t => |(d : ℝ → ℝ) t|)
          have hdabs_norm : ‖dabs‖ = ‖d‖ := by
            have hsq : ‖dabs‖ ^ 2 = ‖d‖ ^ 2 := by
              rw [norm_sq_L2Ioo_eq_integral, norm_sq_L2Ioo_eq_integral]
              refine integral_congr_ae ?_
              filter_upwards [habs_memLp.coeFn_toLp] with t ht
              rw [ht, sq_abs]
            nlinarith [norm_nonneg dabs, norm_nonneg d]
          have h1norm : ‖smoothToL2 (fun _ => (1 : ℝ)) continuous_const‖ = 1 := by
            have hsq : ‖smoothToL2 (fun _ => (1 : ℝ)) continuous_const‖ ^ 2 = 1 := by
              rw [norm_sq_smoothToL2]; norm_num
            nlinarith [norm_nonneg (smoothToL2 (fun _ => (1 : ℝ)) continuous_const)]
          have hinner : inner ℝ (smoothToL2 (fun _ => (1 : ℝ)) continuous_const) dabs =
              ∫ t in Ioo (0 : ℝ) 1, |(d : ℝ → ℝ) t| := by
            rw [inner_L2Ioo_eq_integral]
            refine integral_congr_ae ?_
            filter_upwards [smoothToL2_coeFn (fun _ => (1 : ℝ)) continuous_const,
              habs_memLp.coeFn_toLp] with t h1 h2
            rw [h1, h2, one_mul]
          have hle := real_inner_le_norm (smoothToL2 (fun _ => (1 : ℝ)) continuous_const) dabs
          rwa [hinner, h1norm, one_mul, hdabs_norm] at hle
        exact hle1.trans hcs
      have hw0_eq : w 0 = smoothToL2 (fun x => c + V x) (continuous_const.add hV) := by
        have h1 : w 0 = smoothToL2 (fun _ => c) continuous_const + smoothToL2 V hV :=
          eq_add_of_sub_eq hc
        rw [h1, smoothToL2_add]
      have hsq : ‖w 0 - smoothToL2 f hf.continuous‖ ^ 2 ≤
          ‖w 1 - smoothToL2 g hg.continuous‖ ^ 2 := by
        rw [hw0_eq, norm_sq_L2Ioo_eq_integral]
        have heq : ∫ x in Ioo (0 : ℝ) 1,
            ((smoothToL2 (fun x => c + V x) (continuous_const.add hV) -
              smoothToL2 f hf.continuous : L2Ioo) : ℝ → ℝ) x ^ 2 =
            ∫ x in Ioo (0 : ℝ) 1, (c + V x - f x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub
              (smoothToL2 (fun x => c + V x) (continuous_const.add hV))
              (smoothToL2 f hf.continuous),
            smoothToL2_coeFn (fun x => c + V x) (continuous_const.add hV),
            smoothToL2_coeFn f hf.continuous] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        rw [heq]
        have hle_int : ∫ x in Ioo (0 : ℝ) 1, (c + V x - f x) ^ 2 ≤
            ∫ _x in Ioo (0 : ℝ) 1, ‖w 1 - smoothToL2 g hg.continuous‖ ^ 2 := by
          refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
          · filter_upwards with x using sq_nonneg _
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            have h1 := hpt x hx
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
        simpa [mu01, Real.volume_Ioo] using hle_int
      nlinarith [norm_nonneg (w 0 - smoothToL2 f hf.continuous),
        norm_nonneg (w 1 - smoothToL2 g hg.continuous)]
    -- Combine ‖w 0 - f‖² + ‖w' - g‖² < 2 * (ε / 2)² < ε²
    refine ⟨f, hf, ?_⟩
    have hsplit_norm : ‖w - smoothToSob (k + 1) f hf‖ ^ 2 =
        ‖w 0 - smoothToL2 f hf.continuous‖ ^ 2 + ‖w' - smoothToSob k g hg‖ ^ 2 := by
      rw [norm_sq_sobolevAmbient, norm_sq_sobolevAmbient, Fin.sum_univ_succ]
      refine congr_arg₂ (· + ·) ?_ ?_
      · change ‖w 0 - smoothToL2 (iteratedDeriv 0 f) (cont_iteratedDeriv hf 0)‖ ^ 2 = _
        rw [smoothToL2_congr (cont_iteratedDeriv hf 0) hf.continuous
          fun x _ => congr_fun iteratedDeriv_zero x]
      · refine Finset.sum_congr rfl fun i _ => ?_
        change ‖w i.succ - smoothToL2 (iteratedDeriv (i.val + 1) f)
            (cont_iteratedDeriv hf (i.val + 1))‖ ^ 2 =
          ‖w i.succ - smoothToL2 (iteratedDeriv i.val g) (cont_iteratedDeriv hg i.val)‖ ^ 2
        rw [smoothToL2_congr (cont_iteratedDeriv hf (i.val + 1)) (cont_iteratedDeriv hg i.val)
          fun x _ => congr_fun (hf_iter i.val) x]
    have h1_le : ‖w 1 - smoothToL2 g hg.continuous‖ ≤ ‖w' - smoothToSob k g hg‖ := by
      have h := PiLp.norm_apply_le (w' - smoothToSob k g hg) 0
      change ‖w 1 - smoothToL2 (iteratedDeriv 0 g) (cont_iteratedDeriv hg 0)‖ ≤ _ at h
      rwa [smoothToL2_congr (cont_iteratedDeriv hg 0) hg.continuous
        fun x _ => congr_fun iteratedDeriv_zero x] at h
    have h0_lt : ‖w 0 - smoothToL2 f hf.continuous‖ < ε / 2 :=
      (h0_bound.trans h1_le).trans_lt happrox'
    have hsq_lt : ‖w - smoothToSob (k + 1) f hf‖ ^ 2 < ε ^ 2 := by
      rw [hsplit_norm]
      nlinarith [norm_nonneg (w 0 - smoothToL2 f hf.continuous),
        norm_nonneg (w' - smoothToSob k g hg)]
    nlinarith [norm_nonneg (w - smoothToSob (k + 1) f hf)]

/-! ### Section 2: Part 2 — Negative result for the standard H^k inner product -/

private lemma part2_negative :
    ¬ ∃ (ι : Type) (f : ι → ℝ → ℝ) (u : ∀ k : ℕ, ι → SobolevAmbient k),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
      (∀ k i, IsSobolev k (u k i) ∧ RepresentsSmooth k (f i) (u k i)) ∧
      (∀ k i j, i ≠ j → inner ℝ (u k i) (u k j) = 0) ∧
      (∀ k, HasDenseSpan k (u k)) := by
  classical
  rintro ⟨ι, f, u, hf_cd, hu_rep, hu_orth, hu_dense⟩
  have hderiv0 : ∀ i : ι, deriv (f i) 0 = 0 := by
    intro i
    have hfi : ContDiff ℝ (⊤ : ℕ∞) (f i) := hf_cd i
    have hu0 : ∀ j, u 0 j = smoothToSob 0 (f j) (hf_cd j) :=
      fun j => eq_of_representsSmooth (hf_cd j) (hu_rep 0 j).2
    have hu1 : ∀ j, u 1 j = smoothToSob 1 (f j) (hf_cd j) :=
      fun j => eq_of_representsSmooth (hf_cd j) (hu_rep 1 j).2
    by_cases hzero : ∫ x in (0 : ℝ)..1, (f i x) ^ 2 = 0
    · have hfi0 : ∀ x ∈ Icc (0 : ℝ) 1, f i x = 0 := by
        have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (f i x) ^ 2 := fun x _ => sq_nonneg _
        have h0' : ∫ x in Icc (0 : ℝ) 1, (f i x) ^ 2 = 0 := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact hzero
        have heq0 := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Icc hnn)
          ((hfi.continuous.pow 2).integrableOn_Icc)).mp h0'
        intro x hx
        by_contra hne
        have hpos : 0 < (f i x) ^ 2 := sq_pos_of_ne_zero hne
        have hopen : ∀ᶠ y in 𝓝 x, 0 < (f i y) ^ 2 :=
          ((hfi.continuous.pow 2).continuousAt).eventually (Ioi_mem_nhds hpos)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hopen
        let a : ℝ := max 0 (x - δ / 2)
        let b : ℝ := min 1 (x + δ / 2)
        have hab : a < b := by
          simp only [a, b, lt_min_iff, max_lt_iff]
          exact ⟨⟨by norm_num, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
        have hsub : Ioo a b ⊆ Icc (0 : ℝ) 1 := fun y hy =>
          ⟨(le_max_left 0 _).trans hy.1.le, hy.2.le.trans (min_le_left 1 _)⟩
        have hpos_on : ∀ y ∈ Ioo a b, 0 < (f i y) ^ 2 := by
          intro y hy
          apply hδ
          rw [Real.dist_eq, abs_lt]
          have h1 : x - δ / 2 < y := (le_max_right 0 _).trans_lt hy.1
          have h2 : y < x + δ / 2 := hy.2.trans_le (min_le_right 1 _)
          constructor <;> linarith
        have hae_ab : ∀ᵐ y ∂(volume.restrict (Ioo a b)), (f i y) ^ 2 = 0 :=
          ae_mono (Measure.restrict_mono hsub le_rfl) heq0
        have hae_pos : ∀ᵐ y ∂(volume.restrict (Ioo a b)), 0 < (f i y) ^ 2 :=
          ae_restrict_of_forall_mem measurableSet_Ioo hpos_on
        have hfalse : ∀ᵐ _y ∂(volume.restrict (Ioo a b)), False := by
          filter_upwards [hae_ab, hae_pos] with y h1 h2; linarith
        rw [ae_iff] at hfalse
        simp at hfalse
        exact hab.not_ge hfalse
      have hd : HasDerivWithinAt (f i) 0 (Icc 0 1) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) (0 : ℝ)).congr hfi0 (hfi0 0 ⟨le_rfl, by norm_num⟩)
      have hd2 : HasDerivWithinAt (f i) (deriv (f i) 0) (Icc 0 1) 0 :=
        (hasDerivAt_of_cd hfi 0).hasDerivWithinAt
      have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
        uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 ⟨le_rfl, by norm_num⟩
      have heqL := congr_arg (fun L : ℝ →L[ℝ] ℝ => L 1) (huniq.eq hd2 hd)
      simpa using heqL
    · have hpos : 0 < ∫ x in (0 : ℝ)..1, (f i x) ^ 2 := by
        have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (f i x) ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        exact lt_of_le_of_ne hnn (Ne.symm hzero)
      set lam : ℝ := (∫ x in (0 : ℝ)..1, (deriv (f i) x) ^ 2) / (∫ x in (0 : ℝ)..1, (f i x) ^ 2)
      let v0 : L2Ioo := smoothToL2 (f i) hfi.continuous
      let v1 : L2Ioo := smoothToL2 (deriv (f i)) (cont_deriv_of_cd hfi)
      let Λ : SobolevAmbient 1 → ℝ := fun w => inner ℝ v1 (w 1) - lam * inner ℝ v0 (w 0)
      have hΛ_sub : ∀ w1 w2 : SobolevAmbient 1, Λ (w1 - w2) = Λ w1 - Λ w2 := by
        intro w1 w2; simp only [Λ, PiLp.sub_apply, inner_sub_right]; ring
      have hΛ_sum : ∀ (s : Finset ι) (a : ι → ℝ),
          Λ (∑ j ∈ s, a j • u 1 j) = ∑ j ∈ s, a j * Λ (u 1 j) := by
        intro s a
        simp only [Λ]
        have h0s : (∑ j ∈ s, a j • u 1 j) 0 = ∑ j ∈ s, a j • (u 1 j) 0 := by simp
        have h1s : (∑ j ∈ s, a j • u 1 j) 1 = ∑ j ∈ s, a j • (u 1 j) 1 := by simp
        rw [h0s, h1s, inner_sum, inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_right, inner_smul_right]; ring
      have hΛ_bound : ∀ w : SobolevAmbient 1, |Λ w| ≤ (‖v1‖ + |lam| * ‖v0‖) * ‖w‖ := by
        intro w
        have h1 : |inner ℝ v1 (w 1)| ≤ ‖v1‖ * ‖w 1‖ := abs_real_inner_le_norm _ _
        have h0 : |inner ℝ v0 (w 0)| ≤ ‖v0‖ * ‖w 0‖ := abs_real_inner_le_norm _ _
        have hw0 : ‖w 0‖ ≤ ‖w‖ := PiLp.norm_apply_le w 0
        have hw1 : ‖w 1‖ ≤ ‖w‖ := PiLp.norm_apply_le w 1
        calc |Λ w| ≤ |inner ℝ v1 (w 1)| + |lam * inner ℝ v0 (w 0)| := abs_sub _ _
          _ = |inner ℝ v1 (w 1)| + |lam| * |inner ℝ v0 (w 0)| := by rw [abs_mul]
          _ ≤ ‖v1‖ * ‖w 1‖ + |lam| * (‖v0‖ * ‖w 0‖) := by gcongr
          _ ≤ ‖v1‖ * ‖w‖ + |lam| * (‖v0‖ * ‖w‖) := by gcongr
          _ = (‖v1‖ + |lam| * ‖v0‖) * ‖w‖ := by ring
      have hΛ_basis : ∀ j : ι, Λ (u 1 j) = 0 := by
        intro j
        rw [hu1 j]
        have heq0 : inner ℝ v0 (smoothToSob 1 (f j) (hf_cd j) 0) =
            ∫ x in (0 : ℝ)..1, f i x * f j x := by
          change inner ℝ (smoothToL2 (f i) _)
            (smoothToL2 (iteratedDeriv 0 (f j)) (cont_iteratedDeriv (hf_cd j) 0)) = _
          rw [inner_smoothToL2]; simp [iteratedDeriv_zero]
        have heq1 : inner ℝ v1 (smoothToSob 1 (f j) (hf_cd j) 1) =
            ∫ x in (0 : ℝ)..1, deriv (f i) x * deriv (f j) x := by
          change inner ℝ (smoothToL2 (deriv (f i)) _)
            (smoothToL2 (iteratedDeriv 1 (f j)) (cont_iteratedDeriv (hf_cd j) 1)) = _
          rw [inner_smoothToL2]; simp [iteratedDeriv_one]
        change inner ℝ v1 (smoothToSob 1 (f j) (hf_cd j) 1) -
          lam * inner ℝ v0 (smoothToSob 1 (f j) (hf_cd j) 0) = 0
        rw [heq0, heq1]
        by_cases hji : i = j
        · subst hji
          simp only [lam]
          have hsq0 : ∫ x in (0 : ℝ)..1, f i x * f i x = ∫ x in (0 : ℝ)..1, (f i x) ^ 2 :=
            intervalIntegral.integral_congr fun x _ => (sq (f i x)).symm
          have hsq1 : ∫ x in (0 : ℝ)..1, deriv (f i) x * deriv (f i) x =
              ∫ x in (0 : ℝ)..1, (deriv (f i) x) ^ 2 :=
            intervalIntegral.integral_congr fun x _ => (sq (deriv (f i) x)).symm
          rw [hsq0, hsq1, div_mul_cancel₀ _ hpos.ne', sub_self]
        · have ho0 := hu_orth 0 i j hji
          have ho1 := hu_orth 1 i j hji
          rw [hu0 i, hu0 j, inner_smoothToSob] at ho0
          rw [hu1 i, hu1 j, inner_smoothToSob] at ho1
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add,
            Fin.val_zero, Fin.val_succ, iteratedDeriv_zero, iteratedDeriv_one] at ho0 ho1
          have h10 : ∫ x in (0 : ℝ)..1, deriv (f i) x * deriv (f j) x = 0 := by linarith
          rw [ho0, h10]; ring
      have hΛ_smooth : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g →
          (∫ x in (0 : ℝ)..1, deriv (f i) x * deriv g x) -
            lam * (∫ x in (0 : ℝ)..1, f i x * g x) = 0 := by
        intro g hg
        let w : SobolevAmbient 1 := smoothToSob 1 g hg
        have hΛw : Λ w = 0 := by
          by_contra hne
          have hposΛ : 0 < |Λ w| := abs_pos.mpr hne
          set M : ℝ := ‖v1‖ + |lam| * ‖v0‖ + 1
          have hM_pos : 0 < M := by positivity
          obtain ⟨s, a, happrox⟩ := hu_dense 1 w (isSobolev_smoothToSob 1 g hg)
            (|Λ w| / M) (div_pos hposΛ hM_pos)
          have h0 : Λ (∑ j ∈ s, a j • u 1 j) = 0 := by
            rw [hΛ_sum]
            exact Finset.sum_eq_zero fun j _ => by rw [hΛ_basis j, mul_zero]
          have hbound := hΛ_bound (w - ∑ j ∈ s, a j • u 1 j)
          rw [hΛ_sub, h0, sub_zero] at hbound
          have hle1 : (‖v1‖ + |lam| * ‖v0‖) * ‖w - ∑ j ∈ s, a j • u 1 j‖ <
              M * (|Λ w| / M) := by
            have hlt1 : ‖v1‖ + |lam| * ‖v0‖ < M := by linarith
            calc (‖v1‖ + |lam| * ‖v0‖) * ‖w - ∑ j ∈ s, a j • u 1 j‖
                ≤ M * ‖w - ∑ j ∈ s, a j • u 1 j‖ := by gcongr
              _ < M * (|Λ w| / M) := mul_lt_mul_of_pos_left happrox hM_pos
          rw [mul_div_cancel₀ _ hM_pos.ne'] at hle1
          linarith
        have heq0 : inner ℝ v0 (w 0) = ∫ x in (0 : ℝ)..1, f i x * g x := by
          change inner ℝ (smoothToL2 (f i) _)
            (smoothToL2 (iteratedDeriv 0 g) (cont_iteratedDeriv hg 0)) = _
          rw [inner_smoothToL2]; simp [iteratedDeriv_zero]
        have heq1 : inner ℝ v1 (w 1) = ∫ x in (0 : ℝ)..1, deriv (f i) x * deriv g x := by
          change inner ℝ (smoothToL2 (deriv (f i)) _)
            (smoothToL2 (iteratedDeriv 1 g) (cont_iteratedDeriv hg 1)) = _
          rw [inner_smoothToL2]; simp [iteratedDeriv_one]
        change inner ℝ v1 (w 1) - lam * inner ℝ v0 (w 0) = 0 at hΛw
        rwa [heq0, heq1] at hΛw
      have hibp_all : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g →
          deriv (f i) 1 * g 1 - deriv (f i) 0 * g 0 -
            ∫ x in (0 : ℝ)..1, (iteratedDeriv 2 (f i) x + lam * f i x) * g x = 0 := by
        intro g hg
        have h1 := hΛ_smooth g hg
        have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (f i)) := cd_deriv hfi
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
          (fun x _ => hasDerivAt_of_cd hcd1 x)
          (fun x _ => hasDerivAt_of_cd hg x)
          ((cont_deriv_of_cd hcd1).intervalIntegrable 0 1)
          ((cont_deriv_of_cd hg).intervalIntegrable 0 1)
        have h2 : ∫ x in (0 : ℝ)..1, (iteratedDeriv 2 (f i) x + lam * f i x) * g x =
            (∫ x in (0 : ℝ)..1, deriv (deriv (f i)) x * g x) +
            lam * (∫ x in (0 : ℝ)..1, f i x * g x) := by
          have ha : ∀ x, (iteratedDeriv 2 (f i) x + lam * f i x) * g x =
              deriv (deriv (f i)) x * g x + lam * (f i x * g x) := fun x => by
            rw [iteratedDeriv_succ, iteratedDeriv_one]; ring
          simp_rw [ha]
          rw [intervalIntegral.integral_add
            (f := fun x => deriv (deriv (f i)) x * g x)
            (g := fun x => lam * (f i x * g x))
            (((cont_deriv_of_cd hcd1).mul hg.continuous).intervalIntegrable 0 1)
            ((continuous_const.mul (hfi.continuous.mul hg.continuous)).intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul]
        linarith [h1, hibp, h2]
      let q : ℝ → ℝ := fun x => iteratedDeriv 2 (f i) x + lam * f i x
      have hq_cont : Continuous q :=
        (cont_iteratedDeriv hfi 2).add (continuous_const.mul hfi.continuous)
      have hq_L2 : smoothToL2 q hq_cont = 0 := by
        apply eq_zero_of_integral_mul_smooth_eq_zero
        intro φ hφ_cd hφ_supp
        have h0 : φ 0 = 0 := by
          by_contra hne
          exact lt_irrefl (0 : ℝ) (hφ_supp (subset_tsupport φ (Function.mem_support.mpr hne))).1
        have h1 : φ 1 = 0 := by
          by_contra hne
          exact lt_irrefl (1 : ℝ) (hφ_supp (subset_tsupport φ (Function.mem_support.mpr hne))).2
        have h3 := hibp_all φ hφ_cd
        rw [h0, h1, mul_zero, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h3
        have heq : ∫ x in Ioo (0 : ℝ) 1, (smoothToL2 q hq_cont : ℝ → ℝ) x * φ x =
            ∫ x in Ioo (0 : ℝ) 1, q x * φ x := by
          refine integral_congr_ae ?_
          filter_upwards [smoothToL2_coeFn q hq_cont] with x hx; rw [hx]
        rw [heq, integral_Ioo_eq_intervalIntegral]
        exact h3
      have htest := hibp_all (fun x => 1 - x) (contDiff_const.sub contDiff_id)
      have hq_int : ∫ x in (0 : ℝ)..1, q x * (1 - x) = 0 := by
        have h0 : inner ℝ (smoothToL2 q hq_cont)
            (smoothToL2 (fun x => 1 - x) (continuous_const.sub continuous_id)) = 0 := by
          rw [hq_L2, inner_zero_left]
        rwa [inner_smoothToL2] at h0
      change deriv (f i) 1 * (1 - 1) - deriv (f i) 0 * (1 - 0) -
        ∫ x in (0 : ℝ)..1, q x * (1 - x) = 0 at htest
      linarith
  let w : SobolevAmbient 2 := smoothToSob 2 id contDiff_id
  obtain ⟨s, a, happrox⟩ :=
    hu_dense 2 w (isSobolev_smoothToSob 2 id contDiff_id) (1 / 2) (by norm_num)
  let h : ℝ → ℝ := fun x => ∑ i ∈ s, a i * f i x
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h :=
    ContDiff.sum fun i _ => contDiff_const.mul (hf_cd i)
  have hsum_eq : ∑ i ∈ s, a i • u 2 i = smoothToSob 2 h hh_cd := by
    have hrep : RepresentsSmooth 2 h (∑ i ∈ s, a i • u 2 i) := by
      intro m
      have hms : (∑ i ∈ s, a i • u 2 i) m = ∑ i ∈ s, a i • (u 2 i) m := by simp
      rw [hms]
      have hfn : ∀ t : Finset ι,
          ((∑ i ∈ t, a i • (u 2 i) m : L2Ioo) : ℝ → ℝ) =ᵐ[mu01]
            fun x => ∑ i ∈ t, a i * iteratedDeriv m.val (f i) x := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℝ 2 mu01
        | insert j t hj ih =>
          rw [Finset.sum_insert hj]
          filter_upwards [Lp.coeFn_add (a j • (u 2 j) m) (∑ i ∈ t, a i • (u 2 i) m),
            Lp.coeFn_smul (a j) ((u 2 j) m), (hu_rep 2 j).2 m, ih] with x hadd hsmul hfj hih
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hfj, hih,
            Finset.sum_insert hj]
      refine (hfn s).trans (Eventually.of_forall fun x => ?_)
      symm
      change iteratedDeriv m.val (fun y => ∑ i ∈ s, (fun z => a i * f i z) y) x = _
      rw [iteratedDeriv_fun_sum
        (fun i _ => (contDiff_const.mul (hf_cd i)).contDiffAt.of_le (nat_le_top_withTop _))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsm : (fun z => a i * f i z) = a i • f i := rfl
      rw [hsm, iteratedDeriv_const_smul ((hf_cd i).contDiffAt.of_le (nat_le_top_withTop _))]
      simp
    exact eq_of_representsSmooth hh_cd hrep
  have hh_deriv0 : deriv h 0 = 0 := by
    change deriv (fun y => ∑ i ∈ s, (fun z => a i * f i z) y) 0 = 0
    rw [deriv_fun_sum (fun i _ => (diff_of_cd (contDiff_const.mul (hf_cd i))).differentiableAt)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [deriv_const_mul _ (diff_of_cd (hf_cd i)).differentiableAt, hderiv0 i, mul_zero]
  rw [hsum_eq] at happrox
  have hdiff_eq : w - smoothToSob 2 h hh_cd =
      smoothToSob 2 (fun x => x - h x) (contDiff_id.sub hh_cd) := by
    have h1 := smoothToSob_add 2 id (fun x => (-1 : ℝ) * h x) contDiff_id (contDiff_const.mul hh_cd)
    rw [smoothToSob_smul 2 (-1) h hh_cd] at h1
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (smoothToSob 2 h hh_cd), ← h1]
    apply PiLp.ext; intro m
    refine smoothToL2_congr (cont_iteratedDeriv (contDiff_id.add (contDiff_const.mul hh_cd)) m.val)
      (cont_iteratedDeriv (contDiff_id.sub hh_cd) m.val) fun x _ => ?_
    have heq : (fun y => id y + (-1 : ℝ) * h y) = (fun y => id y - h y) := by ext y; simp [id]; ring
    rw [heq]
  have hnorm_sq : ‖w - smoothToSob 2 h hh_cd‖ ^ 2 =
      (∫ x in (0 : ℝ)..1, (x - h x) ^ 2) +
      (∫ x in (0 : ℝ)..1, (1 - deriv h x) ^ 2) +
      (∫ x in (0 : ℝ)..1, (- iteratedDeriv 2 h x) ^ 2) := by
    rw [hdiff_eq, norm_sq_smoothToSob]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add,
      Fin.val_zero, Fin.val_succ, iteratedDeriv_zero, iteratedDeriv_one]
    have hd1 : ∀ x, deriv (fun y => y - h y) x = 1 - deriv h x := fun x =>
      ((hasDerivAt_id x).sub (hasDerivAt_of_cd hh_cd x)).deriv
    have hd2 : ∀ x, iteratedDeriv (1 + 1) (fun y => y - h y) x =
      - iteratedDeriv 2 h x := fun x => by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have : deriv (fun y => y - h y) = fun y => 1 - deriv h y := funext hd1
      rw [this]
      have hd1' : deriv (fun y => 1 - deriv h y) x = 0 - deriv (deriv h) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_of_cd (cd_deriv hh_cd) x)).deriv
      rw [hd1', zero_sub, iteratedDeriv_succ, iteratedDeriv_one]
    simp_rw [hd1, hd2]
    ring
  have hid : (1 : ℝ) = (∫ x in (0 : ℝ)..1, (1 - deriv h x)) +
      (∫ x in (0 : ℝ)..1, (deriv h x - deriv h 0)) := by
    rw [← intervalIntegral.integral_add
      (f := fun x => 1 - deriv h x) (g := fun x => deriv h x - deriv h 0)
      ((continuous_const.sub (cont_deriv_of_cd hh_cd)).intervalIntegrable 0 1)
      (((cont_deriv_of_cd hh_cd).sub continuous_const).intervalIntegrable 0 1)]
    have hfun : ∀ x, (1 - deriv h x) + (deriv h x - deriv h 0) = 1 := fun x => by
      rw [hh_deriv0]; ring
    simp_rw [hfun]; norm_num
  have hcs1 : (∫ x in (0 : ℝ)..1, (1 - deriv h x)) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (1 - deriv h x) ^ 2 := by
    let u1 : L2Ioo := smoothToL2 (fun _ => (1 : ℝ)) continuous_const
    let u2 : L2Ioo := smoothToL2 (fun x => 1 - deriv h x)
      (continuous_const.sub (cont_deriv_of_cd hh_cd))
    have h1 := inner_smoothToL2 (fun _ => (1 : ℝ)) (fun x => 1 - deriv h x)
      continuous_const (continuous_const.sub (cont_deriv_of_cd hh_cd))
    have hle : |∫ x in (0 : ℝ)..1, 1 * (1 - deriv h x)| ≤ ‖u1‖ * ‖u2‖ := by
      have := abs_real_inner_le_norm u1 u2
      rwa [show inner ℝ u1 u2 = ∫ x in (0 : ℝ)..1, 1 * (1 - deriv h x) from h1] at this
    have hsq1 : ‖u1‖ ^ 2 = 1 := by rw [norm_sq_smoothToL2]; norm_num
    have hsq2 : ‖u2‖ ^ 2 = ∫ x in (0 : ℝ)..1, (1 - deriv h x) ^ 2 :=
      norm_sq_smoothToL2 (fun x => 1 - deriv h x) (continuous_const.sub (cont_deriv_of_cd hh_cd))
    have hsq_le : (∫ x in (0 : ℝ)..1, 1 * (1 - deriv h x)) ^ 2 ≤ (‖u1‖ * ‖u2‖) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (norm_nonneg u1) (norm_nonneg u2))])
    rw [mul_pow, hsq1, one_mul, hsq2] at hsq_le
    simpa only [one_mul] using hsq_le
  have hcs2 : (∫ x in (0 : ℝ)..1, (deriv h x - deriv h 0)) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (- iteratedDeriv 2 h x) ^ 2 := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        |deriv h x - deriv h 0| ≤ ∫ t in (0 : ℝ)..1, |iteratedDeriv 2 h t| := by
      intro x hx
      have hftc : deriv h x - deriv h 0 = ∫ t in (0 : ℝ)..x, iteratedDeriv 2 h t := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
          (fun t _ => hasDerivAt_of_cd (cd_deriv hh_cd) t)
          ((cont_deriv_of_cd (cd_deriv hh_cd)).intervalIntegrable 0 x)
        rw [← h]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [hftc]
      calc |∫ t in (0 : ℝ)..x, iteratedDeriv 2 h t|
          ≤ ∫ t in (0 : ℝ)..x, |iteratedDeriv 2 h t| :=
            intervalIntegral.abs_integral_le_integral_abs hx.1
        _ ≤ ∫ t in (0 : ℝ)..1, |iteratedDeriv 2 h t| := by
            rw [intervalIntegral.integral_of_le hx.1,
              intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            refine setIntegral_mono_set
              ((cont_iteratedDeriv hh_cd 2).abs.integrableOn_Ioc)
              (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))
    have hM_le : |∫ x in (0 : ℝ)..1, (deriv h x - deriv h 0)| ≤
        ∫ t in (0 : ℝ)..1, |iteratedDeriv 2 h t| := by
      calc |∫ x in (0 : ℝ)..1, (deriv h x - deriv h 0)|
          ≤ ∫ x in (0 : ℝ)..1, |deriv h x - deriv h 0| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ _x in (0 : ℝ)..1, (∫ t in (0 : ℝ)..1, |iteratedDeriv 2 h t|) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (((cont_deriv_of_cd hh_cd).sub continuous_const).abs.intervalIntegrable 0 1)
              (continuous_const.intervalIntegrable 0 1) hpt
        _ = ∫ t in (0 : ℝ)..1, |iteratedDeriv 2 h t| := by simp
    have hcs_abs : (∫ t in (0 : ℝ)..1, |iteratedDeriv 2 h t|) ^ 2 ≤
        ∫ t in (0 : ℝ)..1, (- iteratedDeriv 2 h t) ^ 2 := by
      let u1 : L2Ioo := smoothToL2 (fun _ => (1 : ℝ)) continuous_const
      let u2 : L2Ioo := smoothToL2 (fun t => |iteratedDeriv 2 h t|)
        (cont_iteratedDeriv hh_cd 2).abs
      have h1 := inner_smoothToL2 (fun _ => (1 : ℝ)) (fun t => |iteratedDeriv 2 h t|)
        continuous_const (cont_iteratedDeriv hh_cd 2).abs
      have hle : |(∫ t in (0 : ℝ)..1, 1 * |iteratedDeriv 2 h t|)| ≤ ‖u1‖ * ‖u2‖ := by
        have := abs_real_inner_le_norm u1 u2
        rwa [show inner ℝ u1 u2 = ∫ t in (0 : ℝ)..1, 1 * |iteratedDeriv 2 h t| from h1] at this
      have hsq1 : ‖u1‖ ^ 2 = 1 := by rw [norm_sq_smoothToL2]; norm_num
      have hsq2 : ‖u2‖ ^ 2 = ∫ t in (0 : ℝ)..1, |iteratedDeriv 2 h t| ^ 2 :=
        norm_sq_smoothToL2 (fun t => |iteratedDeriv 2 h t|) (cont_iteratedDeriv hh_cd 2).abs
      have hsq_le : (∫ t in (0 : ℝ)..1, 1 * |iteratedDeriv 2 h t|) ^ 2 ≤ (‖u1‖ * ‖u2‖) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (norm_nonneg u1) (norm_nonneg u2))])
      rw [mul_pow, hsq1, one_mul, hsq2] at hsq_le
      simpa only [one_mul, sq_abs, neg_sq] using hsq_le
    have hsq_M : (∫ x in (0 : ℝ)..1, (deriv h x - deriv h 0)) ^ 2 ≤
        (∫ t in (0 : ℝ)..1, |iteratedDeriv 2 h t|) ^ 2 := by
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, |iteratedDeriv 2 h t| :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hnn])
    exact hsq_M.trans hcs_abs
  have hI0_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (x - h x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hnorm_sq_lt : ‖w - smoothToSob 2 h hh_cd‖ ^ 2 < 1 / 4 := by
    nlinarith [norm_nonneg (w - smoothToSob 2 h hh_cd)]
  nlinarith [sq_nonneg ((∫ x in (0 : ℝ)..1, (1 - deriv h x)) -
    (∫ x in (0 : ℝ)..1, (deriv h x - deriv h 0)))]

/-! ### Section 3: Smooth calculus helpers & Seeley extension operator -/

/-- Iterated derivative of an affine composition `f (a * y + b)`. -/
private lemma iteratedDeriv_comp_affine (a b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun y => f (a * y + b)) x = a ^ n * iteratedDeriv n f (a * x + b) := by
  intro n
  induction n with
  | zero => intro x; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun y => f (a * y + b)) =
        fun y => a ^ n * iteratedDeriv n f (a * y + b) := funext ih
    rw [heq]
    have hcomp : HasDerivAt (fun y => a ^ n * iteratedDeriv n f (a * y + b))
        (a ^ n * (deriv (iteratedDeriv n f) (a * x + b) * (a * 1))) x := by
      have h1 : HasDerivAt (fun y => a * y + b) (a * 1) x :=
        ((hasDerivAt_id x).const_mul a).add_const b
      exact ((hasDerivAt_of_cd (cd_iteratedDeriv hf n) (a * x + b)).comp x h1).const_mul (a ^ n)
    rw [hcomp.deriv, iteratedDeriv_succ]
    ring

private lemma iteratedDeriv_comp_mul (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => f (a * y)) x = a ^ n * iteratedDeriv n f (a * x) := by
  simpa using iteratedDeriv_comp_affine a 0 hf n x

private lemma iteratedDeriv_comp_one_sub {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => f (1 - y)) x = (-1 : ℝ) ^ n * iteratedDeriv n f (1 - x) := by
  have heq : (fun y : ℝ => f (1 - y)) = (fun y => f ((-1 : ℝ) * y + 1)) := by
    ext y; congr 1; ring
  rw [heq, iteratedDeriv_comp_affine (-1) 1 hf n x]
  congr 2; ring

private lemma contDiff_comp_affine (a b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => f (a * y + b)) :=
  hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private lemma contDiff_comp_mul (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => f (a * y)) :=
  hf.comp (contDiff_const.mul contDiff_id)

/-- Gluing two smooth functions at `0`. -/
private noncomputable def glueZero (g₁ g₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then g₁ x else g₂ x

private lemma hasDerivAt_glueZero {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    (h0 : g₁ 0 = g₂ 0) (h1 : deriv g₁ 0 = deriv g₂ 0) (x : ℝ) :
    HasDerivAt (glueZero g₁ g₂) (glueZero (deriv g₁) (deriv g₂) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : glueZero g₁ g₂ =ᶠ[𝓝 x] g₂ := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [glueZero, not_le.mpr (Set.mem_Iio.mp hy)]
    have hd := (hasDerivAt_of_cd hg₂ x).congr_of_eventuallyEq hev
    simpa [glueZero, not_le.mpr hx] using hd
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ho1 := (Asymptotics.isLittleO_iff.mp
      (hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_of_cd hg₁ 0))) hc
    have ho2 := (Asymptotics.isLittleO_iff.mp
      (hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_of_cd hg₂ 0))) hc
    filter_upwards [ho1, ho2] with h hh1 hh2
    simp only [zero_add, glueZero, le_refl, ↓reduceIte] at hh1 hh2 ⊢
    by_cases hh : 0 ≤ h
    · simpa [hh] using hh1
    · simpa [hh, h0, h1] using hh2
  · have hev : glueZero g₁ g₂ =ᶠ[𝓝 x] g₁ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [glueZero, le_of_lt (Set.mem_Ioi.mp hy)]
    have hd := (hasDerivAt_of_cd hg₁ x).congr_of_eventuallyEq hev
    simpa [glueZero, le_of_lt hx] using hd

private lemma contDiff_nat_glueZero :
    ∀ (n : ℕ) {g₁ g₂ : ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) g₁ → ContDiff ℝ (⊤ : ℕ∞) g₂ →
      (∀ r : ℕ, iteratedDeriv r g₁ 0 = iteratedDeriv r g₂ 0) →
      ContDiff ℝ n (glueZero g₁ g₂) := by
  intro n
  induction n with
  | zero =>
    intro g₁ g₂ hg₁ hg₂ hmatch
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    have h0 : g₁ 0 = g₂ 0 := by simpa [iteratedDeriv_zero] using hmatch 0
    have h1 : deriv g₁ 0 = deriv g₂ 0 := by simpa [iteratedDeriv_one] using hmatch 1
    exact Differentiable.continuous fun x => (hasDerivAt_glueZero hg₁ hg₂ h0 h1 x).differentiableAt
  | succ n ih =>
    intro g₁ g₂ hg₁ hg₂ hmatch
    have h0 : g₁ 0 = g₂ 0 := by simpa [iteratedDeriv_zero] using hmatch 0
    have h1 : deriv g₁ 0 = deriv g₂ 0 := by simpa [iteratedDeriv_one] using hmatch 1
    have hd : ∀ x, HasDerivAt (glueZero g₁ g₂) (glueZero (deriv g₁) (deriv g₂) x) x :=
      hasDerivAt_glueZero hg₁ hg₂ h0 h1
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    have hdeq : deriv (glueZero g₁ g₂) = glueZero (deriv g₁) (deriv g₂) :=
      funext fun x => (hd x).deriv
    rw [hdeq]
    refine ih (cd_deriv hg₁) (cd_deriv hg₂) fun r => ?_
    simpa [iteratedDeriv_succ'] using hmatch (r + 1)

private lemma contDiff_glueZero {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    (hmatch : ∀ r : ℕ, iteratedDeriv r g₁ 0 = iteratedDeriv r g₂ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (glueZero g₁ g₂) :=
  contDiff_infty.mpr fun n => contDiff_nat_glueZero n hg₁ hg₂ hmatch

private lemma iteratedDeriv_glueZero :
    ∀ (r : ℕ) {g₁ g₂ : ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) g₁ → ContDiff ℝ (⊤ : ℕ∞) g₂ →
      (∀ m : ℕ, iteratedDeriv m g₁ 0 = iteratedDeriv m g₂ 0) →
      ∀ x : ℝ, iteratedDeriv r (glueZero g₁ g₂) x =
        glueZero (iteratedDeriv r g₁) (iteratedDeriv r g₂) x := by
  intro r
  induction r with
  | zero =>
    intro g₁ g₂ _ _ _ x
    simp [iteratedDeriv_zero, glueZero]
  | succ r ih =>
    intro g₁ g₂ hg₁ hg₂ hmatch x
    have h0 : g₁ 0 = g₂ 0 := by simpa [iteratedDeriv_zero] using hmatch 0
    have h1 : deriv g₁ 0 = deriv g₂ 0 := by simpa [iteratedDeriv_one] using hmatch 1
    have hdeq : deriv (glueZero g₁ g₂) = glueZero (deriv g₁) (deriv g₂) :=
      funext fun y => (hasDerivAt_glueZero hg₁ hg₂ h0 h1 y).deriv
    rw [iteratedDeriv_succ', hdeq]
    have hmatch' : ∀ m : ℕ, iteratedDeriv m (deriv g₁) 0 = iteratedDeriv m (deriv g₂) 0 :=
      fun m => by simpa [iteratedDeriv_succ'] using hmatch (m + 1)
    rw [ih (cd_deriv hg₁) (cd_deriv hg₂) hmatch' x]
    simp only [glueZero, iteratedDeriv_succ']

/-- Helper: `ContDiff ℝ (⊤ : ℕ∞)` for a series of smooth functions with summable `C^r` bounds. -/
private lemma contDiff_tsum_real {ι : Type*} (h : ι → ℝ → ℝ)
    (hh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i))
    (M : ℕ → ι → ℝ) (hM_sum : ∀ r, Summable (M r))
    (hM_bound : ∀ r i x, |iteratedDeriv r (h i) x| ≤ M r i) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑' i, h i x) ∧
      ∀ r x, iteratedDeriv r (fun y => ∑' i, h i y) x = ∑' i, iteratedDeriv r (h i) x := by
  have hv : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (M k) := fun k _ => hM_sum k
  have h'f : ∀ (k : ℕ) (i : ι) (x : ℝ), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ k (h i) x‖ ≤ M k i := fun k i x _ => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hM_bound k i x
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑' i, h i x) :=
    contDiff_tsum hh hv h'f
  refine ⟨hcd, ?_⟩
  intro r
  induction r with
  | zero => intro x; simp [iteratedDeriv_zero]
  | succ r ih =>
    intro x
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv r (fun y => ∑' i, h i y) = fun y => ∑' i, iteratedDeriv r (h i) y :=
      funext ih
    rw [heq]
    have hdiff : ∀ i, Differentiable ℝ (iteratedDeriv r (h i)) :=
      fun i => diff_of_cd (cd_iteratedDeriv (hh i) r)
    have hdb : ∀ i y, ‖deriv (iteratedDeriv r (h i)) y‖ ≤ M (r + 1) i := fun i y => by
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact hM_bound (r + 1) i y
    have h0sum : Summable (fun i => iteratedDeriv r (h i) 0) :=
      Summable.of_norm_bounded (hM_sum r) fun i => by
        rw [Real.norm_eq_abs]; exact hM_bound r i 0
    have hd := deriv_tsum_apply (hM_sum (r + 1)) hdiff hdb h0sum x
    rw [hd]
    simp_rw [iteratedDeriv_succ]

/-! #### Explicit Seeley weights `seeleyA` -/

private noncomputable def seeleyTerm (j m : ℕ) : ℝ :=
  if m = j then 1 else (1 + (2 : ℝ) ^ m) / ((2 : ℝ) ^ m - (2 : ℝ) ^ j)

private noncomputable def seeleyAN (j N : ℕ) : ℝ :=
  ∏ m ∈ Finset.range (N + 1), seeleyTerm j m

private noncomputable def seeleyBound (j : ℕ) : ℝ :=
  Real.exp 4 * (2 : ℝ) ^ (2 * j) / (2 : ℝ) ^ (j * (j + 1) / 2)

private lemma seeleyBound_nonneg (j : ℕ) : 0 ≤ seeleyBound j := by
  unfold seeleyBound; positivity

private lemma sum_range_add_tri (j : ℕ) :
    (∑ m ∈ Finset.range j, m) + j * (j + 1) / 2 = j * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h1 : (j + 1) * (j + 2) / 2 = j * (j + 1) / 2 + (j + 1) := by
      have he : 2 ∣ j * (j + 1) := Nat.even_mul_succ_self j |>.two_dvd
      rcases he with ⟨t, ht⟩
      have h2 : (j + 1) * (j + 2) = 2 * (t + (j + 1)) := by nlinarith
      rw [h2, ht]
      omega
    rw [h1]
    nlinarith

private lemma sum_half_pow_le_one (k : ℕ) :
    ∑ t ∈ Finset.range k, ((1 : ℝ) / 2) ^ (t + 1) ≤ 1 := by
  have h : ∀ n : ℕ, ∑ t ∈ Finset.range n, ((1 : ℝ) / 2) ^ (t + 1) = 1 - ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h k]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ k := by positivity
  linarith

private lemma seeleyTerm_gt_one {j m : ℕ} (hjm : j < m) : 1 < seeleyTerm j m := by
  simp only [seeleyTerm, ne_of_gt hjm, ↓reduceIte]
  have hpow : (2 : ℝ) ^ j < (2 : ℝ) ^ m := by
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hjm
  have hden : 0 < (2 : ℝ) ^ m - (2 : ℝ) ^ j := sub_pos.mpr hpow
  rw [one_lt_div hden]
  have hjpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  linarith

private lemma seeleyTerm_neg {j m : ℕ} (hmj : m < j) : seeleyTerm j m < 0 := by
  simp only [seeleyTerm, ne_of_lt hmj, ↓reduceIte]
  have hpow : (2 : ℝ) ^ m < (2 : ℝ) ^ j :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hmj
  exact div_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hpow)

private lemma seeleyTerm_lt_bound {j m : ℕ} (hmj : m < j) :
    |seeleyTerm j m| ≤ 4 * (2 : ℝ) ^ m / (2 : ℝ) ^ j := by
  simp only [seeleyTerm, ne_of_lt hmj, ↓reduceIte]
  have hpow : (2 : ℝ) ^ m < (2 : ℝ) ^ j :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hmj
  have hden_pos : 0 < (2 : ℝ) ^ j - (2 : ℝ) ^ m := sub_pos.mpr hpow
  have habs : |(1 + (2 : ℝ) ^ m) / ((2 : ℝ) ^ m - (2 : ℝ) ^ j)| =
      (1 + (2 : ℝ) ^ m) / ((2 : ℝ) ^ j - (2 : ℝ) ^ m) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + (2 : ℝ) ^ m),
      abs_of_neg (sub_neg.mpr hpow), neg_sub]
  rw [habs]
  have hnum : 1 + (2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ m := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hden : (2 : ℝ) ^ j / 2 ≤ (2 : ℝ) ^ j - (2 : ℝ) ^ m := by
    have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (j - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_sub_one_of_lt hmj)
    have h2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      have hj : 1 ≤ j := by omega
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ']
    linarith
  calc (1 + (2 : ℝ) ^ m) / ((2 : ℝ) ^ j - (2 : ℝ) ^ m)
      ≤ (2 * (2 : ℝ) ^ m) / ((2 : ℝ) ^ j / 2) := by
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 4 * (2 : ℝ) ^ m / (2 : ℝ) ^ j := by ring

private lemma seeleyTerm_gt_bound {j m : ℕ} (hjm : j < m) :
    seeleyTerm j m ≤ Real.exp (4 * ((1 : ℝ) / 2) ^ (m - j)) := by
  simp only [seeleyTerm, ne_of_gt hjm, ↓reduceIte]
  have hpow : (2 : ℝ) ^ j < (2 : ℝ) ^ m :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hjm
  have hden_pos : 0 < (2 : ℝ) ^ m - (2 : ℝ) ^ j := sub_pos.mpr hpow
  have hsplit : (1 + (2 : ℝ) ^ m) / ((2 : ℝ) ^ m - (2 : ℝ) ^ j) =
      1 + (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ m - (2 : ℝ) ^ j) := by
    field_simp [hden_pos.ne']; ring
  rw [hsplit]
  have hnum : 1 + (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ j := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hden : (2 : ℝ) ^ m / 2 ≤ (2 : ℝ) ^ m - (2 : ℝ) ^ j := by
    have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (m - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_sub_one_of_lt hjm)
    have h2 : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      have hm : 1 ≤ m := by omega
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    linarith
  have hfrac : (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ m - (2 : ℝ) ^ j) ≤
      4 * ((1 : ℝ) / 2) ^ (m - j) := by
    calc (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ m - (2 : ℝ) ^ j)
        ≤ (2 * (2 : ℝ) ^ j) / ((2 : ℝ) ^ m / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 4 * ((2 : ℝ) ^ j / (2 : ℝ) ^ m) := by ring
      _ = 4 * ((1 : ℝ) / 2) ^ (m - j) := by
          congr 1
          have hm : j + (m - j) = m := Nat.add_sub_cancel' (le_of_lt hjm)
          conv_lhs => rw [← hm, pow_add]
          rw [one_div, inv_pow]
          field_simp
  calc 1 + (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ m - (2 : ℝ) ^ j)
      ≤ 1 + 4 * ((1 : ℝ) / 2) ^ (m - j) := by linarith
    _ ≤ Real.exp (4 * ((1 : ℝ) / 2) ^ (m - j)) := by
        linarith [Real.add_one_le_exp (4 * ((1 : ℝ) / 2) ^ (m - j))]

private lemma abs_seeleyAN_le (j N : ℕ) (hN : j ≤ N) :
    |seeleyAN j N| ≤ seeleyBound j := by
  unfold seeleyAN seeleyBound
  have hsplit : Finset.range (N + 1) =
      Finset.range j ∪ ({j} ∪ Finset.Ico (j + 1) (N + 1)) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range j) ({j} ∪ Finset.Ico (j + 1) (N + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hm ⊢
    omega
  have hdisj2 : Disjoint ({j} : Finset ℕ) (Finset.Ico (j + 1) (N + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm
    simp only [Finset.mem_singleton, Finset.mem_Ico] at hm ⊢
    omega
  rw [hsplit, Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton,
    show seeleyTerm j j = 1 by simp [seeleyTerm], one_mul, abs_mul]
  have hleft : |∏ m ∈ Finset.range j, seeleyTerm j m| ≤
      (2 : ℝ) ^ (2 * j) / (2 : ℝ) ^ (j * (j + 1) / 2) := by
    rw [Finset.abs_prod]
    calc ∏ m ∈ Finset.range j, |seeleyTerm j m|
        ≤ ∏ m ∈ Finset.range j, (4 * (2 : ℝ) ^ m / (2 : ℝ) ^ j) := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun m hm =>
            seeleyTerm_lt_bound (Finset.mem_range.mp hm)
      _ = (2 : ℝ) ^ (2 * j) / (2 : ℝ) ^ (j * (j + 1) / 2) := by
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum, ← pow_mul]
          have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          rw [h4, div_eq_div_iff (by positivity) (by positivity)]
          have hsum := sum_range_add_tri j
          calc (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ (∑ m ∈ Finset.range j, m) *
                (2 : ℝ) ^ (j * (j + 1) / 2)
              = (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ ((∑ m ∈ Finset.range j, m) + j * (j + 1) / 2) := by
                rw [pow_add]; ring
            _ = (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ (j * j) := by rw [hsum]
  have hright : |∏ m ∈ Finset.Ico (j + 1) (N + 1), seeleyTerm j m| ≤ Real.exp 4 := by
    have hpos : ∀ m ∈ Finset.Ico (j + 1) (N + 1), 0 ≤ seeleyTerm j m := fun m hm =>
      le_of_lt (lt_trans zero_lt_one (seeleyTerm_gt_one (by
        have := (Finset.mem_Ico.mp hm).1; omega)))
    rw [abs_of_nonneg (Finset.prod_nonneg hpos)]
    calc ∏ m ∈ Finset.Ico (j + 1) (N + 1), seeleyTerm j m
        ≤ ∏ m ∈ Finset.Ico (j + 1) (N + 1), Real.exp (4 * ((1 : ℝ) / 2) ^ (m - j)) := by
          refine Finset.prod_le_prod hpos fun m hm =>
            seeleyTerm_gt_bound (by have := (Finset.mem_Ico.mp hm).1; omega)
      _ = Real.exp (∑ m ∈ Finset.Ico (j + 1) (N + 1), 4 * ((1 : ℝ) / 2) ^ (m - j)) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp 4 := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.mul_sum]
          have hbij : ∑ m ∈ Finset.Ico (j + 1) (N + 1), ((1 : ℝ) / 2) ^ (m - j) =
              ∑ t ∈ Finset.range (N - j), ((1 : ℝ) / 2) ^ (t + 1) := by
            refine Finset.sum_nbij (fun m => m - (j + 1)) ?_ ?_ ?_ ?_
            · intro m hm
              simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
            · intro m₁ hm₁ m₂ hm₂ h
              simp only [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
              dsimp only at h; omega
            · intro t ht
              simp only [Finset.mem_coe, Finset.mem_range] at ht
              refine ⟨t + (j + 1), Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
              dsimp only; omega
            · intro m hm
              simp only [Finset.mem_Ico] at hm
              congr 1; omega
          rw [hbij]
          linarith [sum_half_pow_le_one (N - j)]
  calc |∏ m ∈ Finset.range j, seeleyTerm j m| *
        |∏ m ∈ Finset.Ico (j + 1) (N + 1), seeleyTerm j m|
      ≤ ((2 : ℝ) ^ (2 * j) / (2 : ℝ) ^ (j * (j + 1) / 2)) * Real.exp 4 := by
        exact mul_le_mul hleft hright (abs_nonneg _) (by positivity)
    _ = Real.exp 4 * (2 : ℝ) ^ (2 * j) / (2 : ℝ) ^ (j * (j + 1) / 2) := by ring

private lemma seeleyAN_sign_pos (j N : ℕ) (hN : j ≤ N) :
    0 < (-1 : ℝ) ^ j * seeleyAN j N := by
  unfold seeleyAN
  have hsplit : Finset.range (N + 1) =
      Finset.range j ∪ ({j} ∪ Finset.Ico (j + 1) (N + 1)) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range j) ({j} ∪ Finset.Ico (j + 1) (N + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hm ⊢
    omega
  have hdisj2 : Disjoint ({j} : Finset ℕ) (Finset.Ico (j + 1) (N + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm
    simp only [Finset.mem_singleton, Finset.mem_Ico] at hm ⊢
    omega
  rw [hsplit, Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton,
    show seeleyTerm j j = 1 by simp [seeleyTerm], one_mul, ← mul_assoc]
  have hleft : 0 < (-1 : ℝ) ^ j * ∏ m ∈ Finset.range j, seeleyTerm j m := by
    have heq : (-1 : ℝ) ^ j * ∏ m ∈ Finset.range j, seeleyTerm j m =
        ∏ m ∈ Finset.range j, (- seeleyTerm j m) := by
      rw [Finset.prod_neg, Finset.card_range]
    rw [heq]
    exact Finset.prod_pos fun m hm => neg_pos.mpr (seeleyTerm_neg (Finset.mem_range.mp hm))
  have hright : 0 < ∏ m ∈ Finset.Ico (j + 1) (N + 1), seeleyTerm j m :=
    Finset.prod_pos fun m hm => lt_trans zero_lt_one (seeleyTerm_gt_one (by
      have := (Finset.mem_Ico.mp hm).1; omega))
  exact mul_pos hleft hright

private noncomputable def seeleyA (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * ⨆ n : ℕ, (-1 : ℝ) ^ j * seeleyAN j (j + n)

private lemma tendsto_seeleyAN (j : ℕ) :
    Tendsto (fun N => seeleyAN j N) atTop (𝓝 (seeleyA j)) := by
  let u : ℕ → ℝ := fun n => (-1 : ℝ) ^ j * seeleyAN j (j + n)
  have hu_mono : Monotone u := by
    refine monotone_nat_of_le_succ fun n => ?_
    change (-1 : ℝ) ^ j * seeleyAN j (j + n) ≤ (-1 : ℝ) ^ j * seeleyAN j (j + (n + 1))
    have hstep : seeleyAN j (j + (n + 1)) = seeleyAN j (j + n) * seeleyTerm j (j + n + 1) := by
      unfold seeleyAN
      rw [show j + (n + 1) + 1 = (j + n + 1) + 1 by omega, Finset.prod_range_succ]
    rw [hstep, ← mul_assoc]
    have hpos : 0 < (-1 : ℝ) ^ j * seeleyAN j (j + n) := seeleyAN_sign_pos j (j + n) (by omega)
    have hgt : 1 ≤ seeleyTerm j (j + n + 1) := le_of_lt (seeleyTerm_gt_one (by omega))
    nlinarith
  have hu_bdd : BddAbove (Set.range u) := by
    refine ⟨seeleyBound j, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := abs_seeleyAN_le j (j + n) (by omega)
    have hpos := seeleyAN_sign_pos j (j + n) (by omega)
    have habs : |u n| = |seeleyAN j (j + n)| := by
      simp [u, abs_mul]
    linarith [abs_of_pos hpos]
  have htu : Tendsto u atTop (𝓝 (⨆ n, u n)) := tendsto_atTop_ciSup hu_mono hu_bdd
  have hmul : Tendsto (fun n => (-1 : ℝ) ^ j * u n) atTop (𝓝 (seeleyA j)) :=
    htu.const_mul ((-1 : ℝ) ^ j)
  have heq : (fun n => (-1 : ℝ) ^ j * u n) = (fun n => seeleyAN j (j + n)) := by
    ext n
    simp only [u, ← mul_assoc, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow, one_mul]
  rw [heq] at hmul
  rw [← Filter.tendsto_add_atTop_iff_nat j]
  simpa [add_comm] using hmul

private lemma abs_seeleyA_le (j : ℕ) : |seeleyA j| ≤ seeleyBound j := by
  have ht : Tendsto (fun N => |seeleyAN j N|) atTop (𝓝 |seeleyA j|) :=
    (tendsto_seeleyAN j).abs
  exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨j, fun N hN => abs_seeleyAN_le j N hN⟩)

private lemma summable_seeleyBound_mul_pow (c : ℝ) (hc : 0 ≤ c) :
    Summable (fun j : ℕ => seeleyBound j * c ^ j) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (8 * (c + 1))
  have hpowJ : 8 * (c + 1) ≤ (2 : ℝ) ^ J := by
    have hle : (J : ℝ) ≤ (2 : ℝ) ^ J := by
      exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
    linarith
  have hgeo : Summable (fun j : ℕ => Real.exp 4 * ((1 : ℝ) / 2) ^ j) :=
    summable_geometric_two.mul_left (Real.exp 4)
  refine Summable.of_norm_bounded_eventually hgeo ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨2 * J, fun j hj => ?_⟩
  have hnn : 0 ≤ seeleyBound j * c ^ j := mul_nonneg (seeleyBound_nonneg j) (pow_nonneg hc j)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  unfold seeleyBound
  have htri : J * j ≤ j * (j + 1) / 2 := by
    have h1 : 2 * (J * j) ≤ j * (j + 1) := by nlinarith
    omega
  have hden : ((2 : ℝ) ^ J) ^ j ≤ (2 : ℝ) ^ (j * (j + 1) / 2) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) htri
  have hnum : (2 : ℝ) ^ (2 * j) * c ^ j = (4 * c) ^ j := by
    rw [mul_pow, pow_mul]; norm_num
  have hratio : (4 * c) / (2 : ℝ) ^ J ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc Real.exp 4 * (2 : ℝ) ^ (2 * j) / (2 : ℝ) ^ (j * (j + 1) / 2) * c ^ j
      = Real.exp 4 * (((2 : ℝ) ^ (2 * j) * c ^ j) / (2 : ℝ) ^ (j * (j + 1) / 2)) := by ring
    _ ≤ Real.exp 4 * ((4 * c) ^ j / ((2 : ℝ) ^ J) ^ j) := by
        rw [hnum]
        gcongr
    _ = Real.exp 4 * ((4 * c) / (2 : ℝ) ^ J) ^ j := by rw [div_pow]
    _ ≤ Real.exp 4 * ((1 : ℝ) / 2) ^ j := by
        gcongr

private lemma seeleyAN_lagrange_sum (r N : ℕ) (hrN : r ≤ N) :
    ∑ j ∈ Finset.range (N + 1), seeleyAN j N * (- (2 : ℝ) ^ j) ^ r = 1 := by
  let s : Finset ℕ := Finset.range (N + 1)
  let v : ℕ → ℝ := fun m => - (2 : ℝ) ^ m
  have hvs : Set.InjOn v s := by
    intro a _ b _ hab
    simp only [v, neg_inj] at hab
    exact (StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))) hab
  have hdeg : (Polynomial.X ^ r : Polynomial ℝ).degree < (s.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le hrN
  have hinterp := Lagrange.eq_interpolate (f := (Polynomial.X ^ r : Polynomial ℝ)) hvs hdeg
  have heval := congr_arg (Polynomial.eval (1 : ℝ)) hinterp
  rw [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mul_comm]
  congr 1
  rw [Lagrange.basis, Polynomial.eval_prod]
  unfold seeleyAN
  have hsplit : ∏ m ∈ s, seeleyTerm j m =
      seeleyTerm j j * ∏ m ∈ s.erase j, seeleyTerm j m :=
    (Finset.mul_prod_erase s (seeleyTerm j) hj).symm
  rw [show Finset.range (N + 1) = s from rfl, hsplit,
    show seeleyTerm j j = 1 by simp [seeleyTerm], one_mul]
  refine Finset.prod_congr rfl fun m hm => ?_
  have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
  simp only [seeleyTerm, hmj, ↓reduceIte, Lagrange.basisDivisor, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, v]
  have hden : (2 : ℝ) ^ m - (2 : ℝ) ^ j ≠ 0 := by
    intro h0
    apply hmj
    exact (StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)))
      (sub_eq_zero.mp h0)
  have hden2 : -(2 : ℝ) ^ j - -(2 : ℝ) ^ m = (2 : ℝ) ^ m - (2 : ℝ) ^ j := by ring
  rw [hden2]
  field_simp [hden]
  ring

private lemma tsum_seeleyA_mul_pow (r : ℕ) :
    ∑' j : ℕ, seeleyA j * (- (2 : ℝ) ^ j) ^ r = 1 := by
  let F : ℕ → ℕ → ℝ := fun N j =>
    if j ≤ N then seeleyAN j N * (- (2 : ℝ) ^ j) ^ r else 0
  let B : ℕ → ℝ := fun j => seeleyBound j * ((2 : ℝ) ^ r) ^ j
  have hB_sum : Summable B := summable_seeleyBound_mul_pow ((2 : ℝ) ^ r) (by positivity)
  have hF_bound : ∀ N j, ‖F N j‖ ≤ B j := by
    intro N j
    simp only [F, B, Real.norm_eq_abs]
    by_cases hjN : j ≤ N
    · simp only [hjN, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_of_pos (by positivity : (0:ℝ)<2^j)]
      have hpow : ((2 : ℝ) ^ j) ^ r = ((2 : ℝ) ^ r) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (abs_seeleyAN_le j N hjN) (by positivity)
    · simp only [hjN, ↓reduceIte, abs_zero]
      exact mul_nonneg (seeleyBound_nonneg j) (by positivity)
  have hF_tendsto : ∀ j, Tendsto (fun N => F N j) atTop
      (𝓝 (seeleyA j * (- (2 : ℝ) ^ j) ^ r)) := by
    intro j
    have h1 := (tendsto_seeleyAN j).mul_const ((- (2 : ℝ) ^ j) ^ r)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop j] with N hN
    simp [F, hN]
  have htsum_tendsto : Tendsto (fun N => ∑' j, F N j) atTop
      (𝓝 (∑' j, seeleyA j * (- (2 : ℝ) ^ j) ^ r)) :=
    tendsto_tsum_of_dominated_convergence hB_sum hF_tendsto
      (Eventually.of_forall fun N j => hF_bound N j)
  have hconst : ∀ᶠ N in atTop, ∑' j, F N j = 1 := by
    filter_upwards [Filter.eventually_ge_atTop r] with N hN
    have hfin : ∑' j, F N j = ∑ j ∈ Finset.range (N + 1), seeleyAN j N * (- (2 : ℝ) ^ j) ^ r := by
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [F, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
      · intro j hj
        have : ¬ j ≤ N := by
          simp only [Finset.mem_range] at hj; omega
        simp [F, this]
    rw [hfin]
    exact seeleyAN_lagrange_sum r N hN
  exact tendsto_nhds_unique htsum_tendsto (tendsto_const_nhds.congr' (hconst.mono
    fun _ h => h.symm))

/-! #### Seeley extension operators `extLeft`, `extRight`, `extBoth` -/

private noncomputable def etaLeft : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma etaLeft_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 4) : etaLeft x = 1 := by
  apply etaLeft.one_of_mem_closedBall
  simpa [Real.dist_eq, etaLeft] using hx

private lemma etaLeft_zero_of_abs_ge {x : ℝ} (hx : 1 / 2 ≤ |x|) : etaLeft x = 0 := by
  apply etaLeft.zero_of_le_dist
  simpa [Real.dist_eq, etaLeft] using hx

private lemma eq_zero_of_zero_gt {F : ℝ → ℝ} (hF : Continuous F) (a : ℝ)
    (h0 : ∀ y > a, F y = 0) : F a = 0 := by
  have ht : Tendsto (fun n : ℕ => a + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 a) := by
    simpa [add_zero] using (tendsto_const_nhds (x := a)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hzero : ∀ n : ℕ, F (a + (1 : ℝ) / ((n : ℝ) + 1)) = 0 := fun n =>
    h0 _ (lt_add_of_pos_right a (by positivity))
  exact tendsto_nhds_unique ((hF.tendsto a).comp ht)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hzero n).symm)

private lemma eq_zero_of_zero_lt {F : ℝ → ℝ} (hF : Continuous F) (a : ℝ)
    (h0 : ∀ y < a, F y = 0) : F a = 0 := by
  have ht : Tendsto (fun n : ℕ => a - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 a) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := a)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hzero : ∀ n : ℕ, F (a - (1 : ℝ) / ((n : ℝ) + 1)) = 0 := fun n =>
    h0 _ (sub_lt_self a (by positivity))
  exact tendsto_nhds_unique ((hF.tendsto a).comp ht)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hzero n).symm)

private lemma iteratedDeriv_etaLeft_zero_of_abs_ge (r : ℕ) {x : ℝ} (hx : 1 / 2 ≤ |x|) :
    iteratedDeriv r (fun y => etaLeft y) x = 0 := by
  have hgt_zero : ∀ y : ℝ, 1 / 2 < |y| → iteratedDeriv r (fun z => (etaLeft z : ℝ)) y = 0 := by
    intro y hy
    have hev : (fun z : ℝ => (etaLeft z : ℝ)) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
      exact etaLeft_zero_of_abs_ge (le_of_lt hz)
    rw [hev.iteratedDeriv_eq r]; simp
  by_cases hgt : 1 / 2 < |x|
  · exact hgt_zero x hgt
  · have hEq : |x| = 1 / 2 := le_antisymm (not_lt.mp hgt) hx
    have hcont : Continuous (iteratedDeriv r (fun y => (etaLeft y : ℝ))) :=
      cont_iteratedDeriv etaLeft.contDiff r
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hEq with rfl | rfl
    · exact eq_zero_of_zero_gt hcont (1 / 2) fun y hy =>
        hgt_zero y (by rw [abs_of_pos (by linarith)]; exact hy)
    · exact eq_zero_of_zero_lt hcont (-(1 / 2)) fun y hy =>
        hgt_zero y (by rw [abs_of_neg (by linarith)]; linarith)

private noncomputable def etaSup (i : ℕ) : ℝ :=
  ⨆ x : Icc (-1 / 2 : ℝ) (1 / 2), |iteratedDeriv i (fun y => (etaLeft y : ℝ)) x.1|

private lemma abs_iteratedDeriv_etaLeft_le (i : ℕ) (x : ℝ) :
    |iteratedDeriv i (fun y => (etaLeft y : ℝ)) x| ≤ etaSup i := by
  by_cases hx : |x| < 1 / 2
  · have hmem : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [abs_lt] at hx; exact ⟨by linarith, by linarith⟩
    have hcont : Continuous (fun y : Icc (-1 / 2 : ℝ) (1 / 2) =>
        |iteratedDeriv i (fun z => (etaLeft z : ℝ)) y.1|) :=
      (cont_iteratedDeriv etaLeft.contDiff i).abs.comp continuous_subtype_val
    have hcomp : IsCompact (Set.univ : Set (Icc (-1 / 2 : ℝ) (1 / 2))) := isCompact_univ
    have hbdd : BddAbove (Set.range fun y : Icc (-1 / 2 : ℝ) (1 / 2) =>
        |iteratedDeriv i (fun z => (etaLeft z : ℝ)) y.1|) :=
      (hcomp.image hcont).bddAbove.mono (by simp [Set.image_univ])
    exact le_ciSup hbdd ⟨x, hmem⟩
  · rw [iteratedDeriv_etaLeft_zero_of_abs_ge i (not_lt.mp hx), abs_zero]
    have hcont : Continuous (fun y : Icc (-1 / 2 : ℝ) (1 / 2) =>
        |iteratedDeriv i (fun z => (etaLeft z : ℝ)) y.1|) :=
      (cont_iteratedDeriv etaLeft.contDiff i).abs.comp continuous_subtype_val
    have hbdd : BddAbove (Set.range fun y : Icc (-1 / 2 : ℝ) (1 / 2) =>
        |iteratedDeriv i (fun z => (etaLeft z : ℝ)) y.1|) :=
      (isCompact_univ.image hcont).bddAbove.mono (by simp [Set.image_univ])
    exact le_trans (abs_nonneg _) (le_ciSup hbdd ⟨0, by norm_num⟩)

private lemma etaSup_nonneg (i : ℕ) : 0 ≤ etaSup i :=
  le_trans (abs_nonneg _) (abs_iteratedDeriv_etaLeft_le i 0)

private noncomputable def extLeftTerm (f : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  seeleyA j * etaLeft ((2 : ℝ) ^ j * x) * f (- (2 : ℝ) ^ j * x)

private noncomputable def extLeftNeg (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, extLeftTerm f j x

private noncomputable def extLeft (f : ℝ → ℝ) : ℝ → ℝ :=
  glueZero f (extLeftNeg f)

private noncomputable def extRight (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  extLeft (fun y => f (1 - y)) (1 - x)

private noncomputable def chiExt : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 2, 5 / 8, by norm_num, by norm_num⟩

private noncomputable def extBoth (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  chiExt x * extRight (extLeft f) x

private lemma iteratedDeriv_extLeftTerm {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (j r : ℕ) (x : ℝ) :
    iteratedDeriv r (extLeftTerm f j) x =
      seeleyA j * ∑ i ∈ Finset.range (r + 1),
        (r.choose i : ℝ) * ((2 : ℝ) ^ j) ^ i *
          iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x) *
          (- (2 : ℝ) ^ j) ^ (r - i) * iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x) := by
  have h1 : extLeftTerm f j = fun y =>
      seeleyA j * (etaLeft ((2 : ℝ) ^ j * y) * f (- (2 : ℝ) ^ j * y)) := by
    ext y; simp only [extLeftTerm]; ring
  rw [h1]
  have hcd_eta : ContDiff ℝ (⊤ : ℕ∞) (fun y => (etaLeft ((2 : ℝ) ^ j * y) : ℝ)) :=
    contDiff_comp_mul ((2 : ℝ) ^ j) etaLeft.contDiff
  have hcd_f : ContDiff ℝ (⊤ : ℕ∞) (fun y => f (- (2 : ℝ) ^ j * y)) :=
    contDiff_comp_mul (- (2 : ℝ) ^ j) hf
  have hsm : (fun y => seeleyA j * (etaLeft ((2 : ℝ) ^ j * y) * f (- (2 : ℝ) ^ j * y))) =
      seeleyA j • (fun y => etaLeft ((2 : ℝ) ^ j * y) * f (- (2 : ℝ) ^ j * y)) := rfl
  rw [hsm, iteratedDeriv_const_smul ((hcd_eta.mul hcd_f).contDiffAt.of_le (nat_le_top_withTop _))]
  simp only [smul_eq_mul]
  congr 1
  rw [iteratedDeriv_fun_mul (hcd_eta.contDiffAt.of_le (nat_le_top_withTop _))
    (hcd_f.contDiffAt.of_le (nat_le_top_withTop _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_comp_mul ((2 : ℝ) ^ j) etaLeft.contDiff i x,
    iteratedDeriv_comp_mul (- (2 : ℝ) ^ j) hf (r - i) x]
  ring

private lemma exists_summable_bound_extLeftTerm {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ M : ℕ → ℕ → ℝ, (∀ r, Summable (M r)) ∧
      ∀ r j x, |iteratedDeriv r (extLeftTerm f j) x| ≤ M r j := by
  have hf_bdd : ∀ m : ℕ, ∃ B ≥ 0, ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      |iteratedDeriv m f y| ≤ B := by
    intro m
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (cont_iteratedDeriv hf m).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun y hy =>
      le_trans (by simpa [Real.norm_eq_abs] using hB y hy) (le_max_left _ _)⟩
  choose Bf hBf_nn hBf using hf_bdd
  let C : ℕ → ℝ := fun r =>
    ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * etaSup i * Bf (r - i)
  refine ⟨fun r j => C r * (seeleyBound j * ((2 : ℝ) ^ r) ^ j),
    fun r => (summable_seeleyBound_mul_pow ((2 : ℝ) ^ r) (by positivity)).mul_left (C r), ?_⟩
  intro r j x
  rw [iteratedDeriv_extLeftTerm hf j r x, abs_mul]
  have hsum_le : |∑ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) * ((2 : ℝ) ^ j) ^ i *
        iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x) *
        (- (2 : ℝ) ^ j) ^ (r - i) * iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)| ≤
      C r * ((2 : ℝ) ^ r) ^ j := by
    calc |∑ i ∈ Finset.range (r + 1), _|
        ≤ ∑ i ∈ Finset.range (r + 1),
            |(r.choose i : ℝ) * ((2 : ℝ) ^ j) ^ i *
              iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x) *
              (- (2 : ℝ) ^ j) ^ (r - i) * iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * etaSup i * Bf (r - i) * ((2 : ℝ) ^ r) ^ j := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases hx : |(2 : ℝ) ^ j * x| < 1 / 2
          · have hmem : - (2 : ℝ) ^ j * x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
              rw [abs_lt] at hx
              exact ⟨by linarith, by linarith⟩
            have hpow : ((2 : ℝ) ^ j) ^ i * ((2 : ℝ) ^ j) ^ (r - i) = ((2 : ℝ) ^ r) ^ j := by
              rw [← pow_add, Nat.add_sub_of_le hir, ← pow_mul, ← pow_mul, mul_comm]
            have habs_eq : |(r.choose i : ℝ) * ((2 : ℝ) ^ j) ^ i *
                iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x) *
                (- (2 : ℝ) ^ j) ^ (r - i) * iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)| =
                ((r.choose i : ℝ) * |iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j *
                  x)|) *
                  |iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)| * ((2 : ℝ) ^ r) ^ j := by
              have hch : |(r.choose i : ℝ)| = (r.choose i : ℝ) :=
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r.choose i))
              have h2j : |(2 : ℝ) ^ j| = (2 : ℝ) ^ j := abs_of_pos (by positivity)
              simp only [abs_mul, abs_pow, abs_neg, hch, h2j]
              rw [← hpow]; ring
            rw [habs_eq]
            have h1 : (r.choose i : ℝ) *
                |iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x)| ≤
                (r.choose i : ℝ) * etaSup i :=
              mul_le_mul_of_nonneg_left (abs_iteratedDeriv_etaLeft_le i _) (Nat.cast_nonneg _)
            have h2 : ((r.choose i : ℝ) *
                |iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x)|) *
                |iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)| ≤
                ((r.choose i : ℝ) * etaSup i) * Bf (r - i) :=
              mul_le_mul h1 (hBf (r - i) _ hmem) (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (etaSup_nonneg i))
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
          · rw [iteratedDeriv_etaLeft_zero_of_abs_ge i (not_lt.mp hx)]
            simp only [mul_zero, zero_mul, abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (etaSup_nonneg i))
              (hBf_nn (r - i))) (by positivity)
      _ = C r * ((2 : ℝ) ^ r) ^ j := by rw [← Finset.sum_mul]
  calc |seeleyA j| * |∑ i ∈ Finset.range (r + 1), _|
      ≤ seeleyBound j * (C r * ((2 : ℝ) ^ r) ^ j) :=
        mul_le_mul (abs_seeleyA_le j) hsum_le (abs_nonneg _) (seeleyBound_nonneg j)
    _ = C r * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) := by ring

private lemma contDiff_extLeftNeg {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (extLeftNeg f) ∧
      ∀ r x, iteratedDeriv r (extLeftNeg f) x = ∑' j : ℕ, iteratedDeriv r (extLeftTerm f j) x := by
  have hterm_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (extLeftTerm f j) := fun j =>
    (contDiff_const.mul (contDiff_comp_mul ((2 : ℝ) ^ j) etaLeft.contDiff)).mul
      (contDiff_comp_mul (- (2 : ℝ) ^ j) hf)
  obtain ⟨M, hM_sum, hM_bd⟩ := exists_summable_bound_extLeftTerm hf
  exact contDiff_tsum_real (extLeftTerm f) hterm_cd M hM_sum hM_bd

private lemma iteratedDeriv_extLeftNeg_zero {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r : ℕ) :
    iteratedDeriv r (extLeftNeg f) 0 = iteratedDeriv r f 0 := by
  rw [(contDiff_extLeftNeg hf).2 r 0]
  have hterm : ∀ j : ℕ,
      iteratedDeriv r (extLeftTerm f j) 0 =
        seeleyA j * (- (2 : ℝ) ^ j) ^ r * iteratedDeriv r f 0 := by
    intro j
    have hev : extLeftTerm f j =ᶠ[𝓝 (0 : ℝ)]
        fun y => seeleyA j * f (- (2 : ℝ) ^ j * y) := by
      have hopen : IsOpen {y : ℝ | |(2 : ℝ) ^ j * y| < 1 / 4} :=
        isOpen_lt (continuous_const.mul continuous_id).abs continuous_const
      filter_upwards [hopen.mem_nhds (by simp : |(2 : ℝ) ^ j * (0 : ℝ)| < 1 / 4)] with y hy
      simp [extLeftTerm, etaLeft_one_of_abs_le hy.le]
    rw [hev.iteratedDeriv_eq r]
    have hsm : (fun y => seeleyA j * f (- (2 : ℝ) ^ j * y)) =
        seeleyA j • (fun y => f (- (2 : ℝ) ^ j * y)) := rfl
    rw [hsm, iteratedDeriv_const_smul
      ((contDiff_comp_mul (- (2 : ℝ) ^ j) hf).contDiffAt.of_le (nat_le_top_withTop _))]
    simp only [smul_eq_mul]
    rw [iteratedDeriv_comp_mul (- (2 : ℝ) ^ j) hf r 0, mul_zero]
    ring
  simp_rw [hterm, tsum_mul_right, tsum_seeleyA_mul_pow r, one_mul]

private lemma contDiff_extLeft {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (extLeft f) :=
  contDiff_glueZero hf (contDiff_extLeftNeg hf).1 fun r => (iteratedDeriv_extLeftNeg_zero hf r).symm

private lemma contDiff_extRight {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (extRight f) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => f (1 - y)) := hf.comp (contDiff_const.sub contDiff_id)
  exact (contDiff_extLeft h1).comp (contDiff_const.sub contDiff_id)

private lemma contDiff_extBoth {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (extBoth f) :=
  chiExt.contDiff.mul (contDiff_extRight (contDiff_extLeft hf))

private lemma extLeft_eq_self {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) : extLeft f x = f x := by
  simp [extLeft, glueZero, hx]

private lemma extBoth_eq_on_Icc {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    extBoth f x = f x := by
  have hχ : chiExt x = 1 := by
    apply chiExt.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    change x ∈ Icc (1 / 2 - 1 / 2) (1 / 2 + 1 / 2)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [extBoth, hχ, one_mul, extRight]
  rw [extLeft_eq_self (sub_nonneg.mpr hx.2), sub_sub_cancel, extLeft_eq_self hx.1]

private lemma extBoth_eq_zero_outside (f : ℝ → ℝ) {x : ℝ} (hx : x ∉ Ioo (-1 / 8 : ℝ) (9 / 8)) :
    extBoth f x = 0 := by
  have hχ : chiExt x = 0 := by
    apply chiExt.zero_of_le_dist
    rw [Real.dist_eq]
    change 5 / 8 ≤ |x - 1 / 2|
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    exact hx ⟨by linarith, by linarith⟩
  simp [extBoth, hχ]

private lemma extLeft_congr_Icc {f g : ℝ → ℝ} (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x)
    {x : ℝ} (hx : x ≤ 1) : extLeft f x = extLeft g x := by
  by_cases hx0 : 0 ≤ x
  · simp [extLeft, glueZero, hx0, hfg x ⟨hx0, hx⟩]
  · simp only [extLeft, glueZero, hx0, ↓reduceIte, extLeftNeg]
    congr 1; ext j
    by_cases hlt : |(2 : ℝ) ^ j * x| < 1 / 2
    · have hmem : - (2 : ℝ) ^ j * x ∈ Icc (0 : ℝ) 1 := by
        rw [abs_lt] at hlt
        have hneg : (2 : ℝ) ^ j * x < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.mp hx0)
        exact ⟨by linarith, by linarith⟩
      simp only [extLeftTerm]
      rw [hfg _ hmem]
    · simp [extLeftTerm, etaLeft_zero_of_abs_ge (not_lt.mp hlt)]

private lemma extBoth_congr_Icc {f g : ℝ → ℝ} (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) (x : ℝ) :
    extBoth f x = extBoth g x := by
  by_cases hx : x ∈ Ioo (-1 / 8 : ℝ) (9 / 8)
  · simp only [extBoth, extRight]
    congr 1
    by_cases hx1 : x ≤ 1
    · rw [extLeft_eq_self (sub_nonneg.mpr hx1), extLeft_eq_self (sub_nonneg.mpr hx1),
        sub_sub_cancel]
      exact extLeft_congr_Icc hfg hx1
    · refine extLeft_congr_Icc (fun y hy => ?_) (by linarith [hx1])
      rw [extLeft_eq_self (sub_nonneg.mpr hy.2), extLeft_eq_self (sub_nonneg.mpr hy.2)]
      exact hfg (1 - y) ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
  · rw [extBoth_eq_zero_outside f hx, extBoth_eq_zero_outside g hx]

private lemma extLeft_add {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : ℝ) : extLeft (fun y => f y + g y) x = extLeft f x + extLeft g x := by
  by_cases hx : 0 ≤ x
  · simp [extLeft, glueZero, hx]
  · simp only [extLeft, glueZero, hx, ↓reduceIte, extLeftNeg]
    obtain ⟨Mf, hMf_sum, hMf_bd⟩ := exists_summable_bound_extLeftTerm hf
    obtain ⟨Mg, hMg_sum, hMg_bd⟩ := exists_summable_bound_extLeftTerm hg
    have hsf : Summable (fun j => extLeftTerm f j x) :=
      Summable.of_norm_bounded (hMf_sum 0) fun j => by
        rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hMf_bd 0 j x
    have hsg : Summable (fun j => extLeftTerm g j x) :=
      Summable.of_norm_bounded (hMg_sum 0) fun j => by
        rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hMg_bd 0 j x
    rw [← hsf.tsum_add hsg]
    congr 1; ext j; simp only [extLeftTerm]; ring

private lemma extLeft_smul (c : ℝ) {f : ℝ → ℝ} (x : ℝ) :
    extLeft (fun y => c * f y) x = c * extLeft f x := by
  by_cases hx : 0 ≤ x
  · simp [extLeft, glueZero, hx]
  · simp only [extLeft, glueZero, hx, ↓reduceIte, extLeftNeg, extLeftTerm]
    rw [← tsum_mul_left]
    congr 1; ext j; ring

private lemma extBoth_add {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : ℝ) : extBoth (fun y => f y + g y) x = extBoth f x + extBoth g x := by
  simp only [extBoth, extRight]
  have h1 : (fun y => extLeft (fun z => f z + g z) (1 - y)) =
      (fun y => extLeft f (1 - y) + extLeft g (1 - y)) := funext fun y => extLeft_add hf hg (1 - y)
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => extLeft f (1 - y)) :=
    (contDiff_extLeft hf).comp (contDiff_const.sub contDiff_id)
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (fun y => extLeft g (1 - y)) :=
    (contDiff_extLeft hg).comp (contDiff_const.sub contDiff_id)
  rw [h1, extLeft_add hcd1 hcd2 (1 - x)]
  ring

private lemma extBoth_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    extBoth (fun y => c * f y) x = c * extBoth f x := by
  simp only [extBoth, extRight]
  have h1 : (fun y => extLeft (fun z => c * f z) (1 - y)) =
      (fun y => c * extLeft f (1 - y)) := funext fun y => extLeft_smul c (1 - y)
  rw [h1, extLeft_smul c (1 - x)]
  ring

/-- Uniform `H^k` norm bound for `extLeft f` on `[-1/2, 1]`. -/
private lemma extLeft_sobolev_bound (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ∑ r : Fin (k + 1), ∫ x in (-1 / 2 : ℝ)..1, (iteratedDeriv r.val (extLeft f) x) ^ 2 ≤
        C * ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2 := by
  -- For each r ≤ k, bound ∫_{-1/2}^0 (extLeft f)^{(r)}(x)^2 dx via weighted Cauchy-Schwarz
  have hneg : ∀ r ≤ k, ∃ Cr > (0 : ℝ), ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ∫ x in (-1 / 2 : ℝ)..0, (iteratedDeriv r (extLeft f) x) ^ 2 ≤
        Cr * ∑ m : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv m.val f x) ^ 2 := by
    intro r hrk
    let S_eta : ℝ := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2
    let A_r : ℝ := ∑' j : ℕ, (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2
    have hA_sum : Summable (fun j : ℕ => (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2) := by
      have hs := summable_seeleyBound_mul_pow ((2 : ℝ) ^ r) (by positivity)
      exact Summable.of_nonneg_of_le (fun j => sq_nonneg _)
        (fun j => by
          have h1 : seeleyBound j * ((2 : ℝ) ^ r) ^ j ≥ 0 :=
            mul_nonneg (seeleyBound_nonneg j) (by positivity)
          have hle_tsum : seeleyBound j * ((2 : ℝ) ^ r) ^ j ≤
              ∑' n, seeleyBound n * ((2 : ℝ) ^ r) ^ n :=
            hs.le_tsum j (fun n _ => mul_nonneg (seeleyBound_nonneg n) (by positivity))
          rw [sq]; exact mul_le_mul_of_nonneg_right hle_tsum h1)
        (hs.mul_left (∑' n, seeleyBound n * ((2 : ℝ) ^ r) ^ n))
    refine ⟨2 * ((r : ℝ) + 1) * (S_eta + 1) * (A_r + 1), by positivity, fun f hf => ?_⟩
    -- Express (extLeft f)^(r) on (-1/2, 0) as tsum of extLeftTerm^(r)
    have hcongr : ∫ x in (-1 / 2 : ℝ)..0, (iteratedDeriv r (extLeft f) x) ^ 2 =
        ∫ x in (-1 / 2 : ℝ)..0, (∑' j : ℕ, iteratedDeriv r (extLeftTerm f j) x) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0),
        intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [extLeft, iteratedDeriv_glueZero r hf (contDiff_extLeftNeg hf).1
        (fun m => (iteratedDeriv_extLeftNeg_zero hf m).symm) x]
      simp only [glueZero, not_le.mpr hx.2, ↓reduceIte, (contDiff_extLeftNeg hf).2 r x]
    rw [hcongr]
    -- Pointwise weighted Cauchy-Schwarz: (∑' j, b_j)^2 ≤ 2 * ∑' j, 2^j * b_j^2
    -- where b_j(x) = iteratedDeriv r (extLeftTerm f j) x.
    -- Prove via finite partial sums and Dominated Convergence!
    let b : ℕ → ℝ → ℝ := fun j x => iteratedDeriv r (extLeftTerm f j) x
    -- First bound each ∫_{-1/2}^0 2^j * (b j x)^2 dx
    have hterm_int : ∀ j : ℕ,
        ∫ x in (-1 / 2 : ℝ)..0, (2 : ℝ) ^ j * (b j x) ^ 2 ≤
          ((r : ℝ) + 1) * S_eta * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
            ∑ m : Fin (k + 1), ∫ y in (0 : ℝ)..1, (iteratedDeriv m.val f y) ^ 2 := by
      intro j
      -- Pointwise bound on (b j x)^2 using Cauchy-Schwarz on Finset.range (r + 1)
      have hpt_sq : ∀ x : ℝ, (b j x) ^ 2 ≤
          ((r : ℝ) + 1) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
            ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
              ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun y => (iteratedDeriv (r - i) f y) ^ 2)
                (- (2 : ℝ) ^ j * x)) := by
        intro x
        simp only [b]
        rw [iteratedDeriv_extLeftTerm hf j r x, mul_pow]
        have hcs_fin : (∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * ((2 : ℝ) ^ j) ^ i *
              iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x) *
              (- (2 : ℝ) ^ j) ^ (r - i) * iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)) ^ 2 ≤
            ((r : ℝ) + 1) * ∑ i ∈ Finset.range (r + 1),
              ((r.choose i : ℝ) * ((2 : ℝ) ^ j) ^ i *
                iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x) *
                (- (2 : ℝ) ^ j) ^ (r - i) * iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)) ^ 2 := by
          have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (r + 1))
            (f := fun i => (r.choose i : ℝ) * ((2 : ℝ) ^ j) ^ i *
              iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x) *
              (- (2 : ℝ) ^ j) ^ (r - i) * iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x))
          simpa [Finset.card_range] using h
        have hsum_le : ∑ i ∈ Finset.range (r + 1),
            ((r.choose i : ℝ) * ((2 : ℝ) ^ j) ^ i *
              iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x) *
              (- (2 : ℝ) ^ j) ^ (r - i) * iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)) ^ 2 ≤
            (((2 : ℝ) ^ r) ^ j) ^ 2 * ∑ i ∈ Finset.range (r + 1),
              ((r.choose i : ℝ) * etaSup i) ^ 2 *
                ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun y => (iteratedDeriv (r - i) f y) ^ 2)
                  (- (2 : ℝ) ^ j * x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases hx : |(2 : ℝ) ^ j * x| < 1 / 2
          · have hmem : - (2 : ℝ) ^ j * x ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
              rw [abs_lt] at hx; exact ⟨by linarith, by linarith⟩
            rw [Set.indicator_of_mem hmem]
            have hpow : (((2 : ℝ) ^ j) ^ i) ^ 2 * ((- (2 : ℝ) ^ j) ^ (r - i)) ^ 2 =
                (((2 : ℝ) ^ r) ^ j) ^ 2 := by
              have h1 : ((- (2 : ℝ) ^ j) ^ (r - i)) ^ 2 = (((2 : ℝ) ^ j) ^ (r - i)) ^ 2 := by
                rw [neg_pow, mul_pow, ← pow_mul, mul_comm (r - i) 2, pow_mul, neg_one_sq,
                  one_pow, one_mul]
              rw [h1, ← mul_pow, ← pow_add, Nat.add_sub_of_le hir, ← pow_mul, ← pow_mul,
                ← pow_mul, ← pow_mul]
              congr 1; ring
            have hsq_eta : (iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x)) ^ 2 ≤
                (etaSup i) ^ 2 := by
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg (etaSup_nonneg i)]; exact abs_iteratedDeriv_etaLeft_le i _)
            calc ((r.choose i : ℝ) * ((2 : ℝ) ^ j) ^ i *
                  iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x) *
                  (- (2 : ℝ) ^ j) ^ (r - i) * iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)) ^ 2
                = (((2 : ℝ) ^ j) ^ i) ^ 2 * ((- (2 : ℝ) ^ j) ^ (r - i)) ^ 2 *
                  ((r.choose i : ℝ) ^ 2 *
                    (iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x)) ^ 2 *
                    (iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)) ^ 2) := by ring
              _ = (((2 : ℝ) ^ r) ^ j) ^ 2 * ((r.choose i : ℝ) ^ 2 *
                    (iteratedDeriv i (fun y => (etaLeft y : ℝ)) ((2 : ℝ) ^ j * x)) ^ 2 *
                    (iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)) ^ 2) := by rw [hpow]
              _ ≤ (((2 : ℝ) ^ r) ^ j) ^ 2 * (((r.choose i : ℝ) * etaSup i) ^ 2 *
                    (iteratedDeriv (r - i) f (- (2 : ℝ) ^ j * x)) ^ 2) := by
                  rw [mul_pow]; gcongr
          · rw [iteratedDeriv_etaLeft_zero_of_abs_ge i (not_lt.mp hx)]
            simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
              (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
        have hseeley_sq : (seeleyA j) ^ 2 ≤ (seeleyBound j) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (seeleyBound_nonneg j)]; exact abs_seeleyA_le j)
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
            ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun y => (iteratedDeriv (r - i) f y) ^ 2)
              (- (2 : ℝ) ^ j * x)) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
            (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
        calc (seeleyA j) ^ 2 * (∑ i ∈ Finset.range (r + 1), _) ^ 2
            ≤ (seeleyBound j) ^ 2 * (((r : ℝ) + 1) * ((((2 : ℝ) ^ r) ^ j) ^ 2 *
                ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
                  ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun y => (iteratedDeriv (r - i) f y) ^ 2)
                    (- (2 : ℝ) ^ j * x)))) :=
              mul_le_mul hseeley_sq (hcs_fin.trans (mul_le_mul_of_nonneg_left hsum_le
                (by positivity)))
                (sq_nonneg _) (sq_nonneg _)
          _ = ((r : ℝ) + 1) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
                ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
                  ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun y => (iteratedDeriv (r - i) f y) ^ 2)
                    (- (2 : ℝ) ^ j * x)) := by ring
      -- Integrate the pointwise bound over [-1/2, 0]
      have hterm_cd : ContDiff ℝ (⊤ : ℕ∞) (extLeftTerm f j) :=
        (contDiff_const.mul (contDiff_comp_mul ((2 : ℝ) ^ j) etaLeft.contDiff)).mul
          (contDiff_comp_mul (- (2 : ℝ) ^ j) hf)
      have hint_lhs : IntervalIntegrable (fun x => (2 : ℝ) ^ j * (b j x) ^ 2) volume (-1 / 2) 0 :=
        (continuous_const.mul ((cont_iteratedDeriv hterm_cd r).pow 2)).intervalIntegrable _ _
      -- Bound each single-i integral by change of variables y = -2^j * x
      have hint_i : ∀ i ∈ Finset.range (r + 1),
          IntervalIntegrable (fun x => (2 : ℝ) ^ j *
            ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun y => (iteratedDeriv (r - i) f y) ^ 2)
              (- (2 : ℝ) ^ j * x))) volume (-1 / 2) 0 ∧
          ∫ x in (-1 / 2 : ℝ)..0, (2 : ℝ) ^ j *
            ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun y => (iteratedDeriv (r - i) f y) ^ 2)
              (- (2 : ℝ) ^ j * x)) ≤
            ∫ y in (0 : ℝ)..1, (iteratedDeriv (r - i) f y) ^ 2 := by
        intro i _
        let g := fun y : ℝ => (iteratedDeriv (r - i) f y) ^ 2
        have hg_cont : Continuous g := (cont_iteratedDeriv hf (r - i)).pow 2
        have hcomp_eq : ∀ x ∈ Ioo (-1 / 2 : ℝ) 0,
            (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator g (- (2 : ℝ) ^ j * x) =
              (Ioo (- (1 / 2 : ℝ) / (2 : ℝ) ^ j) 0).indicator (fun z => g (- (2 : ℝ) ^ j *
                z)) x := by
          intro x hx
          have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          by_cases h1 : - (2 : ℝ) ^ j * x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
          · have h2 : x ∈ Ioo (- (1 / 2 : ℝ) / (2 : ℝ) ^ j) 0 := by
              refine ⟨?_, hx.2⟩
              rw [div_lt_iff₀ hpos]; linarith [h1.2]
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · have h2 : x ∉ Ioo (- (1 / 2 : ℝ) / (2 : ℝ) ^ j) 0 := by
              intro h2
              apply h1
              refine ⟨by nlinarith [h2.2], ?_⟩
              have := (div_lt_iff₀ hpos).mp h2.1
              linarith
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        have hmeas : MeasurableSet (Ioo (- (1 / 2 : ℝ) / (2 : ℝ) ^ j) 0) := measurableSet_Ioo
        have hint_comp : IntegrableOn (fun x => (2 : ℝ) ^ j *
            ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator g (- (2 : ℝ) ^ j *
              x))) (Ioc (-1 / 2) 0) volume := by
          rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
          refine (IntegrableOn.congr_fun ?_ (fun x hx => by rw [hcomp_eq x hx]) measurableSet_Ioo)
          have hc : Continuous (fun z => (2 : ℝ) ^ j * g (- (2 : ℝ) ^ j * z)) :=
            continuous_const.mul (hg_cont.comp (continuous_const.mul continuous_id))
          have h1 : IntegrableOn (fun z => (2 : ℝ) ^ j * g (- (2 : ℝ) ^ j * z))
              (Ioo (-1 / 2) 0) volume := hc.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self
          have h2 := h1.indicator hmeas
          refine h2.congr (Eventually.of_forall fun z => ?_)
          dsimp only
          by_cases hz : z ∈ Ioo (- (1 / 2 : ℝ) / (2 : ℝ) ^ j) 0
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
        refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint_comp, ?_⟩
        -- Change of variables y = - 2^j * x on [-1/2 / 2^j, 0]
        have ha_ge : (-1 / 2 : ℝ) ≤ - (1 / 2 : ℝ) / (2 : ℝ) ^ j := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have h2 : (1 / 2 : ℝ) / (2 : ℝ) ^ j ≤ 1 / 2 := div_le_self (by norm_num) h1
          rw [show (-1 / 2 : ℝ) = - (1 / 2) by ring, neg_div]; linarith
        have ha_neg : - (1 / 2 : ℝ) / (2 : ℝ) ^ j ≤ 0 := by
          have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ j := by positivity
          rw [neg_div]; linarith
        have hstep1 : ∫ x in (-1 / 2 : ℝ)..0, (2 : ℝ) ^ j *
            ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator g (- (2 : ℝ) ^ j * x)) =
            ∫ x in (- (1 / 2 : ℝ) / (2 : ℝ) ^ j)..0, (2 : ℝ) ^ j * g (- (2 : ℝ) ^ j * x) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0),
            intervalIntegral.integral_of_le ha_neg,
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          have heq1 : ∫ x in Ioo (-1 / 2 : ℝ) 0, (2 : ℝ) ^ j *
              ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator g (- (2 : ℝ) ^ j * x)) =
              ∫ x in Ioo (-1 / 2 : ℝ) 0,
                (Ioo (- (1 / 2 : ℝ) / (2 : ℝ) ^ j) 0).indicator
                  (fun z => (2 : ℝ) ^ j * g (- (2 : ℝ) ^ j * z)) x := by
            refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
            rw [hcomp_eq x hx]
            by_cases h2 : x ∈ Ioo (- (1 / 2 : ℝ) / (2 : ℝ) ^ j) 0
            · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
            · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, mul_zero]
          rw [heq1, setIntegral_indicator measurableSet_Ioo,
            Set.inter_eq_right.mpr (Ioo_subset_Ioo_left ha_ge)]
        rw [hstep1]
        have hcv : ∫ x in (- (1 / 2 : ℝ) / (2 : ℝ) ^ j)..0,
            (2 : ℝ) ^ j * g (- (2 : ℝ) ^ j * x) = ∫ y in (0 : ℝ)..(1 / 2), g y := by
          have hcne : (- (2 : ℝ) ^ j) ≠ 0 := neg_ne_zero.mpr (by positivity)
          have h := intervalIntegral.integral_comp_mul_left g (a := - (1 / 2 : ℝ) / (2 : ℝ) ^ j)
            (b := (0 : ℝ)) (c := - (2 : ℝ) ^ j) hcne
          have hmul : - (2 : ℝ) ^ j * (- (1 / 2 : ℝ) / (2 : ℝ) ^ j) = 1 / 2 := by
            have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [h2ne]
          rw [mul_zero, hmul, smul_eq_mul, intervalIntegral.integral_symm (0 : ℝ) (1 / 2)] at h
          rw [intervalIntegral.integral_const_mul, h]
          have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2ne]
        rw [hcv, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact setIntegral_mono_set hg_cont.integrableOn_Ioc
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc_right (by norm_num)))
      -- Combine pointwise bound and single-i bounds
      have hint_rhs : IntervalIntegrable (fun x =>
          ((r : ℝ) + 1) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
            ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
              ((2 : ℝ) ^ j * ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
                (fun y => (iteratedDeriv (r - i) f y) ^ 2) (- (2 : ℝ) ^ j * x))))
          volume (-1 / 2) 0 := by
        refine IntervalIntegrable.const_mul ?_ _
        have hsum_int : ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ Finset.range (r + 1)) →
            IntervalIntegrable (fun x => ∑ i ∈ s, ((r.choose i : ℝ) * etaSup i) ^ 2 *
              ((2 : ℝ) ^ j * ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
                (fun y => (iteratedDeriv (r - i) f y) ^ 2) (- (2 : ℝ) ^ j * x))))
              volume (-1 / 2) 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp [intervalIntegrable_const]
          | insert a s ha ih =>
            intro hs
            have h1 := (hint_i a (hs a (Finset.mem_insert_self a s))).1.const_mul
              (((r.choose a : ℝ) * etaSup a) ^ 2)
            have h2 := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
            simpa only [Finset.sum_insert ha] using h1.add h2
        exact hsum_int (Finset.range (r + 1)) fun _ h => h
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        hint_lhs hint_rhs fun x _ => by
          have h1 := mul_le_mul_of_nonneg_left (hpt_sq x) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
          calc (2 : ℝ) ^ j * (b j x) ^ 2
              ≤ (2 : ℝ) ^ j * (((r : ℝ) + 1) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
                  ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
                    ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
                      (fun y => (iteratedDeriv (r - i) f y) ^ 2) (- (2 : ℝ) ^ j * x))) := h1
            _ = ((r : ℝ) + 1) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
                  ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
                    ((2 : ℝ) ^ j * ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
                      (fun y => (iteratedDeriv (r - i) f y) ^ 2) (- (2 : ℝ) ^ j * x))) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
      have hrhs_eq : ∫ x in (-1 / 2 : ℝ)..0,
          ((r : ℝ) + 1) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
            ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
              ((2 : ℝ) ^ j * ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
                (fun y => (iteratedDeriv (r - i) f y) ^ 2) (- (2 : ℝ) ^ j * x))) =
          ((r : ℝ) + 1) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
            ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
              ∫ x in (-1 / 2 : ℝ)..0, (2 : ℝ) ^ j * ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
                (fun y => (iteratedDeriv (r - i) f y) ^ 2) (- (2 : ℝ) ^ j * x)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (f := fun i x => ((r.choose i : ℝ) * etaSup i) ^ 2 *
            ((2 : ℝ) ^ j * ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
              (fun y => (iteratedDeriv (r - i) f y) ^ 2) (- (2 : ℝ) ^ j * x))))
            fun i hi => (hint_i i hi).1.const_mul _]
        congr 1
        exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
      rw [hrhs_eq] at hmono
      calc ∫ x in (-1 / 2 : ℝ)..0, (2 : ℝ) ^ j * (b j x) ^ 2
          ≤ ((r : ℝ) + 1) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
              ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
                ∫ x in (-1 / 2 : ℝ)..0, (2 : ℝ) ^ j * ((Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
                  (fun y => (iteratedDeriv (r - i) f y) ^ 2) (- (2 : ℝ) ^ j * x)) := hmono
        _ ≤ ((r : ℝ) + 1) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
              ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * etaSup i) ^ 2 *
                (∑ m : Fin (k + 1), ∫ y in (0 : ℝ)..1, (iteratedDeriv m.val f y) ^ 2) := by
            gcongr with i hi
            have hle1 := (hint_i i hi).2
            have hir : r - i < k + 1 := by omega
            have hle2 : ∫ y in (0 : ℝ)..1, (iteratedDeriv (r - i) f y) ^ 2 ≤
                ∑ m : Fin (k + 1), ∫ y in (0 : ℝ)..1, (iteratedDeriv m.val f y) ^ 2 :=
              Finset.single_le_sum (f := fun m : Fin (k + 1) =>
                ∫ y in (0 : ℝ)..1, (iteratedDeriv m.val f y) ^ 2)
                (fun m _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
                (Finset.mem_univ ⟨r - i, hir⟩)
            exact hle1.trans hle2
        _ = ((r : ℝ) + 1) * S_eta * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 *
              ∑ m : Fin (k + 1), ∫ y in (0 : ℝ)..1, (iteratedDeriv m.val f y) ^ 2 := by
            rw [← Finset.sum_mul]; ring
    -- Now pass from finite partial sums to tsum via Dominated Convergence on [-1/2, 0]!
    let S_f : ℝ := ∑ m : Fin (k + 1), ∫ y in (0 : ℝ)..1, (iteratedDeriv m.val f y) ^ 2
    have hS_f_nn : 0 ≤ S_f := Finset.sum_nonneg fun _ _ =>
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hpart_le : ∀ N : ℕ,
        ∫ x in (-1 / 2 : ℝ)..0, (∑ j ∈ Finset.range N, b j x) ^ 2 ≤
          2 * ((r : ℝ) + 1) * S_eta * A_r * S_f := by
      intro N
      have hcs_w : ∀ x : ℝ, (∑ j ∈ Finset.range N, b j x) ^ 2 ≤
          2 * ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * (b j x) ^ 2 := by
        intro x
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
          (fun j => ((1 : ℝ) / 2) ^ (j : ℝ) |>.sqrt) (fun j => ((2 : ℝ) ^ j).sqrt * b j x)
        -- Simpler without rpow: use (1/2)^j = (1 / √(2^j))^2!
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
          (fun j => (Real.sqrt ((2 : ℝ) ^ j))⁻¹)
          (fun j => Real.sqrt ((2 : ℝ) ^ j) * b j x)
        have hlhs : ∑ j ∈ Finset.range N,
            (Real.sqrt ((2 : ℝ) ^ j))⁻¹ * (Real.sqrt ((2 : ℝ) ^ j) * b j x) =
            ∑ j ∈ Finset.range N, b j x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hpos : 0 < Real.sqrt ((2 : ℝ) ^ j) := Real.sqrt_pos.mpr (by positivity)
          field_simp [hpos.ne']
        have hrhs1 : ∑ j ∈ Finset.range N, ((Real.sqrt ((2 : ℝ) ^ j))⁻¹) ^ 2 ≤ 2 := by
          have heq : ∑ j ∈ Finset.range N, ((Real.sqrt ((2 : ℝ) ^ j))⁻¹) ^ 2 =
              ∑ j ∈ Finset.range N, ((1 : ℝ) / 2) ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inv_pow, Real.sq_sqrt (by positivity), one_div, inv_pow]
          rw [heq]
          cases N with
          | zero => norm_num
          | succ n =>
            rw [Finset.sum_range_succ']
            simp only [pow_zero]
            linarith [sum_half_pow_le_one n]
        have hrhs2 : ∑ j ∈ Finset.range N, (Real.sqrt ((2 : ℝ) ^ j) * b j x) ^ 2 =
            ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * (b j x) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hlhs, hrhs2] at hcs2
        have hnn2 : 0 ≤ ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * (b j x) ^ 2 :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)
        exact hcs2.trans (mul_le_mul_of_nonneg_right hrhs1 hnn2)
      have hterm_cont : ∀ j, Continuous (b j) := fun j =>
        cont_iteratedDeriv ((contDiff_const.mul (contDiff_comp_mul
          ((2 : ℝ) ^ j) etaLeft.contDiff)).mul
          (contDiff_comp_mul (- (2 : ℝ) ^ j) hf)) r
      have h1 : ∫ x in (-1 / 2 : ℝ)..0, (∑ j ∈ Finset.range N, b j x) ^ 2 ≤
          ∫ x in (-1 / 2 : ℝ)..0, 2 * ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * (b j x) ^ 2 := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (((continuous_finsetSum _ fun j _ => hterm_cont j).pow 2).intervalIntegrable _ _)
          ((continuous_const.mul (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((hterm_cont j).pow 2))).intervalIntegrable _ _)
          fun x _ => hcs_w x
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (f := fun j x => (2 : ℝ) ^ j * (b j x) ^ 2) fun j _ =>
          (continuous_const.mul ((hterm_cont j).pow 2)).intervalIntegrable _ _] at h1
      calc ∫ x in (-1 / 2 : ℝ)..0, (∑ j ∈ Finset.range N, b j x) ^ 2
          ≤ 2 * ∑ j ∈ Finset.range N, ∫ x in (-1 / 2 : ℝ)..0, (2 : ℝ) ^ j * (b j x) ^ 2 := h1
        _ ≤ 2 * ∑ j ∈ Finset.range N,
              ((r : ℝ) + 1) * S_eta * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 * S_f := by
            gcongr with j _
            exact hterm_int j
        _ = 2 * ((r : ℝ) + 1) * S_eta * S_f *
              ∑ j ∈ Finset.range N, (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 := by
            have heq_f : ∀ j : ℕ,
                ((r : ℝ) + 1) * S_eta * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 * S_f =
                  (((r : ℝ) + 1) * S_eta * S_f) * (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 :=
              fun _ => by ring
            simp_rw [heq_f]
            rw [← Finset.mul_sum, ← mul_assoc]
            ring
        _ ≤ 2 * ((r : ℝ) + 1) * S_eta * S_f * A_r := by
            have hleA : ∑ j ∈ Finset.range N, (seeleyBound j * ((2 : ℝ) ^ r) ^ j) ^ 2 ≤ A_r :=
              hA_sum.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
            have hnn : 0 ≤ 2 * ((r : ℝ) + 1) * S_eta * S_f := by
              have hSeta : 0 ≤ S_eta := Finset.sum_nonneg fun _ _ => sq_nonneg _
              positivity
            exact mul_le_mul_of_nonneg_left hleA hnn
        _ = 2 * ((r : ℝ) + 1) * S_eta * A_r * S_f := by ring
    -- Dominated convergence: partial sums of b j x converge uniformly to ∑' j, b j x
    obtain ⟨M_all, hM_all_sum, hM_all_bd⟩ := exists_summable_bound_extLeftTerm hf
    let M0 : ℕ → ℝ := M_all r
    have hM0_sum : Summable M0 := hM_all_sum r
    have hM0_bd : ∀ j x, |b j x| ≤ M0 j := fun j x => hM_all_bd r j x
    have hM0_nn : ∀ j, 0 ≤ M0 j := fun j => le_trans (abs_nonneg _) (hM0_bd j 0)
    have ht_int : Tendsto (fun N : ℕ => ∫ x in (-1 / 2 : ℝ)..0, (∑ j ∈ Finset.range N, b j x) ^ 2)
        atTop (𝓝 (∫ x in (-1 / 2 : ℝ)..0, (∑' j : ℕ, b j x) ^ 2)) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
      refine tendsto_integral_of_dominated_convergence (fun _ => (∑' j, M0 j) ^ 2) ?_
        (integrableOn_const (by simp)) ?_ ?_
      · intro N
        exact ((continuous_finsetSum _ fun j _ =>
          cont_iteratedDeriv ((contDiff_const.mul (contDiff_comp_mul
            ((2 : ℝ) ^ j) etaLeft.contDiff)).mul
            (contDiff_comp_mul (- (2 : ℝ) ^ j) hf)) r).pow 2).aestronglyMeasurable
      · intro N
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |∑ j ∈ Finset.range N, b j x| ≤ ∑' j, M0 j :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun j _ => hM0_bd j x).trans
              (hM0_sum.sum_le_tsum (Finset.range N) fun j _ => hM0_nn j))
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg (tsum_nonneg hM0_nn)])
      · filter_upwards with x
        have hs : Summable (fun j => b j x) :=
          Summable.of_norm_bounded hM0_sum fun j => by rw [Real.norm_eq_abs]; exact hM0_bd j x
        exact (hs.hasSum.tendsto_sum_nat).pow 2
    have hlim_le : ∫ x in (-1 / 2 : ℝ)..0, (∑' j : ℕ, b j x) ^ 2 ≤
        2 * ((r : ℝ) + 1) * S_eta * A_r * S_f :=
      le_of_tendsto ht_int (Eventually.of_forall hpart_le)
    have hSeta_nn : 0 ≤ S_eta := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hAr_nn : 0 ≤ A_r := tsum_nonneg fun _ => sq_nonneg _
    calc ∫ x in (-1 / 2 : ℝ)..0, (∑' j : ℕ, b j x) ^ 2
        ≤ 2 * ((r : ℝ) + 1) * S_eta * A_r * S_f := hlim_le
      _ ≤ 2 * ((r : ℝ) + 1) * (S_eta + 1) * (A_r + 1) * S_f := by
          gcongr
          · linarith
          · linarith
  choose Cr hCr_pos hCr using hneg
  let Ctot : ℝ := 1 + ∑ r : Fin (k + 1), Cr r.val (Nat.lt_succ_iff.mp r.isLt)
  refine ⟨Ctot, by
    have : 0 ≤ ∑ r : Fin (k + 1), Cr r.val (Nat.lt_succ_iff.mp r.isLt) :=
      Finset.sum_nonneg fun r _ => (hCr_pos r.val (Nat.lt_succ_iff.mp r.isLt)).le
    linarith, fun f hf => ?_⟩
  have hsplit : ∀ r : Fin (k + 1),
      ∫ x in (-1 / 2 : ℝ)..1, (iteratedDeriv r.val (extLeft f) x) ^ 2 =
        (∫ x in (-1 / 2 : ℝ)..0, (iteratedDeriv r.val (extLeft f) x) ^ 2) +
        (∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2) := by
    intro r
    have hcd := contDiff_extLeft hf
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (f := fun x => (iteratedDeriv r.val (extLeft f) x) ^ 2)
      (((cont_iteratedDeriv hcd r.val).pow 2).intervalIntegrable (-1 / 2) 0)
      (((cont_iteratedDeriv hcd r.val).pow 2).intervalIntegrable 0 1)]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rw [extLeft, iteratedDeriv_glueZero r.val hf (contDiff_extLeftNeg hf).1
      (fun m => (iteratedDeriv_extLeftNeg_zero hf m).symm) x]
    simp [glueZero, hx.1]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hneg_sum : ∑ r : Fin (k + 1), ∫ x in (-1 / 2 : ℝ)..0,
    (iteratedDeriv r.val (extLeft f) x) ^ 2 ≤
      (∑ r : Fin (k + 1), Cr r.val (Nat.lt_succ_iff.mp r.isLt)) *
        ∑ m : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv m.val f x) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ => hCr r.val (Nat.lt_succ_iff.mp r.isLt) f hf
  linarith

/-- Uniform `H^k` norm bound for `extBoth f` on `[-1/8, 9/8]`. -/
private lemma extBoth_sobolev_bound (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ∑ r : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f) x) ^ 2 ≤
        C * ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2 := by
  obtain ⟨CL, hCL_pos, hCL⟩ := extLeft_sobolev_bound k
  -- Bound chiExt derivatives on [-1/8, 9/8]
  have hchi_bdd : ∀ i : ℕ, ∃ B ≥ 0, ∀ x ∈ Icc (-1 / 8 : ℝ) (9 / 8),
      |iteratedDeriv i (fun y => (chiExt y : ℝ)) x| ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 / 8 : ℝ)) (b := 9 / 8)).exists_bound_of_continuousOn
      (cont_iteratedDeriv chiExt.contDiff i).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx =>
      le_trans (by simpa [Real.norm_eq_abs] using hB x hx) (le_max_left _ _)⟩
  choose Bchi hBchi_nn hBchi using hchi_bdd
  let Mchi : ℝ := 1 + ∑ r : Fin (k + 1), ((r.val : ℝ) + 1) *
    ∑ i ∈ Finset.range (r.val + 1), ((r.val.choose i : ℝ) * Bchi i) ^ 2
  have hMchi_pos : 0 < Mchi := by
    have : 0 ≤ ∑ r : Fin (k + 1), ((r.val : ℝ) + 1) *
        ∑ i ∈ Finset.range (r.val + 1), ((r.val.choose i : ℝ) * Bchi i) ^ 2 :=
      Finset.sum_nonneg fun r _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  refine ⟨Mchi * (2 * CL), by positivity, fun f hf => ?_⟩
  let g : ℝ → ℝ := extRight (extLeft f)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_extRight (contDiff_extLeft hf)
  -- Step A: bound ∫_{-1/8}^{9/8} (iteratedDeriv r (chiExt * g))^2 in terms of ∫_{-1/8}^{9/8}
  -- (g^(m))^2
  have hmul_bd : ∑ r : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8),
    (iteratedDeriv r.val (extBoth f) x) ^ 2 ≤
      Mchi * ∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 := by
    have hr_bd : ∀ r : Fin (k + 1),
        ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f) x) ^ 2 ≤
          (((r.val : ℝ) + 1) *
            ∑ i ∈ Finset.range (r.val + 1), ((r.val.choose i : ℝ) * Bchi i) ^ 2) *
            ∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 := by
      intro r
      have hpt : ∀ x ∈ Icc (-1 / 8 : ℝ) (9 / 8),
          (iteratedDeriv r.val (extBoth f) x) ^ 2 ≤
            ((r.val : ℝ) + 1) * ∑ i ∈ Finset.range (r.val + 1),
              ((r.val.choose i : ℝ) * Bchi i) ^ 2 * (iteratedDeriv (r.val - i) g x) ^ 2 := by
        intro x hx
        have hleib : iteratedDeriv r.val (extBoth f) x =
            ∑ i ∈ Finset.range (r.val + 1), (r.val.choose i : ℝ) *
              iteratedDeriv i (fun y => (chiExt y : ℝ)) x * iteratedDeriv (r.val - i) g x := by
          exact iteratedDeriv_fun_mul (chiExt.contDiff.contDiffAt.of_le (nat_le_top_withTop _))
            (hg_cd.contDiffAt.of_le (nat_le_top_withTop _))
        rw [hleib]
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (r.val + 1))
          (f := fun i => (r.val.choose i : ℝ) *
            iteratedDeriv i (fun y => (chiExt y : ℝ)) x * iteratedDeriv (r.val - i) g x)
        simp only [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
        refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
          fun i _ => ?_) (by positivity))
        rw [mul_pow, mul_pow, mul_pow]
        have hb : (iteratedDeriv i (fun y => (chiExt y : ℝ)) x) ^ 2 ≤ (Bchi i) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (hBchi_nn i)]; exact hBchi i x hx)
        gcongr
      have hint1 : ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f) x) ^ 2 ≤
          ∫ x in (-1 / 8 : ℝ)..(9 / 8),
            ((r.val : ℝ) + 1) * ∑ i ∈ Finset.range (r.val + 1),
              ((r.val.choose i : ℝ) * Bchi i) ^ 2 * (iteratedDeriv (r.val - i) g x) ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num)
          (((cont_iteratedDeriv (contDiff_extBoth hf) r.val).pow 2).intervalIntegrable _ _)
          ((continuous_const.mul (continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((cont_iteratedDeriv hg_cd
              (r.val - i)).pow 2))).intervalIntegrable _ _)
          hpt
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum
          (f := fun i x => ((r.val.choose i : ℝ) * Bchi i) ^ 2 *
            (iteratedDeriv (r.val - i) g x) ^ 2)
          fun i _ =>
            (continuous_const.mul ((cont_iteratedDeriv hg_cd
              (r.val - i)).pow 2)).intervalIntegrable _ _]
        at hint1
      calc ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f) x) ^ 2
          ≤ ((r.val : ℝ) + 1) * ∑ i ∈ Finset.range (r.val + 1),
              ((r.val.choose i : ℝ) * Bchi i) ^ 2 *
                ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv (r.val - i) g x) ^ 2 := by
            simpa only [intervalIntegral.integral_const_mul] using hint1
        _ ≤ ((r.val : ℝ) + 1) * ∑ i ∈ Finset.range (r.val + 1),
              ((r.val.choose i : ℝ) * Bchi i) ^ 2 *
                (∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8),
                  (iteratedDeriv m.val g x) ^ 2) := by
            gcongr with i hi
            have hir : r.val - i < k + 1 := by omega
            exact Finset.single_le_sum (f := fun m : Fin (k + 1) =>
              ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2)
              (fun _ _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
              (Finset.mem_univ ⟨r.val - i, hir⟩)
        _ = (((r.val : ℝ) + 1) *
              ∑ i ∈ Finset.range (r.val + 1), ((r.val.choose i : ℝ) * Bchi i) ^ 2) *
              ∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 := by
            rw [← Finset.sum_mul, mul_assoc]
    calc ∑ r : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f) x) ^ 2
        ≤ ∑ r : Fin (k + 1), (((r.val : ℝ) + 1) *
            ∑ i ∈ Finset.range (r.val + 1), ((r.val.choose i : ℝ) * Bchi i) ^ 2) *
            ∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 :=
          Finset.sum_le_sum fun r _ => hr_bd r
      _ = (∑ r : Fin (k + 1), ((r.val : ℝ) + 1) *
            ∑ i ∈ Finset.range (r.val + 1), ((r.val.choose i : ℝ) * Bchi i) ^ 2) *
            ∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 := by
          rw [← Finset.sum_mul]
      _ ≤ Mchi * ∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8),
        (iteratedDeriv m.val g x) ^ 2 := by
          have hnn : 0 ≤
            ∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 :=
            Finset.sum_nonneg fun _ _ =>
              intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
          exact mul_le_mul_of_nonneg_right (by linarith [show Mchi = 1 + _ from rfl]) hnn
  -- Step B: bound ∫_{-1/8}^{9/8} (g^(m))^2 ≤ ∫_{-1/2}^1 (extLeft f)^(m)^2 + ∫_{-1/2}^1 (extLeft
  -- (f(1-.)))^(m)^2
  have hg_bd : ∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 ≤
      2 * CL * ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2 := by
    have hsplit : ∀ m : Fin (k + 1),
        ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 ≤
          (∫ x in (-1 / 2 : ℝ)..1, (iteratedDeriv m.val (extLeft f) x) ^ 2) +
          (∫ x in (-1 / 2 : ℝ)..1, (iteratedDeriv m.val (extLeft (fun y => f (1 - y))) x) ^ 2) := by
      intro m
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (f := fun x => (iteratedDeriv m.val g x) ^ 2)
        (((cont_iteratedDeriv hg_cd m.val).pow 2).intervalIntegrable (-1 / 8) 1)
        (((cont_iteratedDeriv hg_cd m.val).pow 2).intervalIntegrable 1 (9 / 8))]
      -- On [-1/8, 1], g agrees with extLeft f!
      have hleft : ∫ x in (-1 / 8 : ℝ)..1, (iteratedDeriv m.val g x) ^ 2 ≤
          ∫ x in (-1 / 2 : ℝ)..1, (iteratedDeriv m.val (extLeft f) x) ^ 2 := by
        have hcongr : ∫ x in (-1 / 8 : ℝ)..1, (iteratedDeriv m.val g x) ^ 2 =
            ∫ x in (-1 / 8 : ℝ)..1, (iteratedDeriv m.val (extLeft f) x) ^ 2 := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 1),
            intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 1),
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
          have hev : g =ᶠ[𝓝 x] extLeft f := by
            filter_upwards [Iio_mem_nhds hx.2] with y hy
            simp only [g, extRight]
            rw [extLeft_eq_self (sub_nonneg.mpr hy.le), sub_sub_cancel]
          rw [hev.iteratedDeriv_eq m.val]
        rw [hcongr, intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1)]
        exact setIntegral_mono_set ((cont_iteratedDeriv
          (contDiff_extLeft hf) m.val).pow 2).integrableOn_Ioc
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc_left (by norm_num)))
      -- On [1, 9/8], g(x) = extLeft (fun y => extLeft f (1 - y)) (1 - x)
      -- and for 1 - x ∈ [-1/8, 0], extLeft (fun y => extLeft f (1 - y)) = extLeft (fun y => f (1 -
      -- y))!
      have hright : ∫ x in (1 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 ≤
          ∫ x in (-1 / 2 : ℝ)..1, (iteratedDeriv m.val (extLeft (fun y => f (1 - y))) x) ^ 2 := by
        let fRev : ℝ → ℝ := fun y => f (1 - y)
        have hfRev : ContDiff ℝ (⊤ : ℕ∞) fRev := hf.comp (contDiff_const.sub contDiff_id)
        have hcongr : ∫ x in (1 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 =
            ∫ x in (1 : ℝ)..(9 / 8), (iteratedDeriv m.val (extLeft fRev) (1 - x)) ^ 2 := by
          rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 9 / 8),
            intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 9 / 8),
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
          have hev : g =ᶠ[𝓝 x] fun y => extLeft fRev (1 - y) := by
            filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
            simp only [g, extRight]
            refine extLeft_congr_Icc (fun z hz => ?_) (by linarith [hy.1])
            exact extLeft_eq_self (sub_nonneg.mpr hz.2)
          rw [hev.iteratedDeriv_eq m.val,
            iteratedDeriv_comp_one_sub (contDiff_extLeft hfRev) m.val x,
            mul_pow, ← pow_mul, mul_comm m.val 2, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [hcongr]
        have hcv : ∫ x in (1 : ℝ)..(9 / 8), (iteratedDeriv m.val (extLeft fRev) (1 - x)) ^ 2 =
            ∫ t in (-1 / 8 : ℝ)..0, (iteratedDeriv m.val (extLeft fRev) t) ^ 2 := by
          have h := intervalIntegral.integral_comp_sub_left
            (fun t => (iteratedDeriv m.val (extLeft fRev) t) ^ 2) (1 : ℝ) (a := (1 : ℝ))
              (b := 9 / 8)
          norm_num at h
          simpa [neg_div] using h
        rw [hcv, intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 0),
          intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1)]
        exact setIntegral_mono_set
          ((cont_iteratedDeriv (contDiff_extLeft hfRev) m.val).pow 2).integrableOn_Ioc
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc (by norm_num) (by norm_num)))
      linarith
    have hsum1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hsplit m
    rw [Finset.sum_add_distrib] at hsum1
    have hL1 := hCL f hf
    let fRev : ℝ → ℝ := fun y => f (1 - y)
    have hfRev : ContDiff ℝ (⊤ : ℕ∞) fRev := hf.comp (contDiff_const.sub contDiff_id)
    have hL2 := hCL fRev hfRev
    have hfRev_eq : ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val fRev x) ^ 2 =
        ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcongr : ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val fRev x) ^ 2 =
          ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f (1 - x)) ^ 2 := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [iteratedDeriv_comp_one_sub hf r.val x, mul_pow, ← pow_mul, mul_comm r.val 2, pow_mul,
          neg_one_sq, one_pow, one_mul]
      rw [hcongr]
      have h := intervalIntegral.integral_comp_sub_left
        (fun t => (iteratedDeriv r.val f t) ^ 2) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      norm_num at h
      exact h
    rw [hfRev_eq] at hL2
    linarith
  calc ∑ r : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f) x) ^ 2
      ≤ Mchi * ∑ m : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv m.val g x) ^ 2 :=
        hmul_bd
    _ ≤ Mchi * (2 * CL * ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2) :=
        mul_le_mul_of_nonneg_left hg_bd hMchi_pos.le
    _ = Mchi * (2 * CL) * ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2 := by
        ring

/-! ### Section 4: 1D Sobolev embedding, Poincaré, and Iterated Hardy inequality -/

/-- Elementary 1D Sobolev sup-norm bound on `[0, 1]`. -/
private lemma sup_le_sobolev1 {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (f x) ^ 2 ≤ 2 * ((∫ t in (0 : ℝ)..1, (f t) ^ 2) + (∫ t in (0 : ℝ)..1, (deriv f t) ^ 2)) := by
  have hdiff : ∀ y ∈ Icc (0 : ℝ) 1, f x = f y + ∫ t in y..x, deriv f t := by
    intro y _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x)
      (fun t _ => hasDerivAt_of_cd hf t) ((cont_deriv_of_cd hf).intervalIntegrable y x)
    linarith
  have hbound_y : ∀ y ∈ Icc (0 : ℝ) 1, |f x| ≤ |f y| + ∫ t in (0 : ℝ)..1, |deriv f t| := by
    intro y hy
    rw [hdiff y hy]
    calc |f y + ∫ t in y..x, deriv f t|
        ≤ |f y| + |∫ t in y..x, deriv f t| := abs_add_le _ _
      _ ≤ |f y| + ∫ t in (0 : ℝ)..1, |deriv f t| := by
          gcongr
          rcases le_total y x with hyx | hxy
          · calc |∫ t in y..x, deriv f t|
                ≤ ∫ t in y..x, |deriv f t| := intervalIntegral.abs_integral_le_integral_abs hyx
              _ ≤ ∫ t in (0 : ℝ)..1, |deriv f t| := by
                  rw [intervalIntegral.integral_of_le hyx,
                    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
                  exact setIntegral_mono_set (cont_deriv_of_cd hf).abs.integrableOn_Ioc
                    (Eventually.of_forall fun _ => abs_nonneg _)
                    (Eventually.of_forall (Ioc_subset_Ioc hy.1 hx.2))
          · rw [intervalIntegral.integral_symm, abs_neg]
            calc |∫ t in x..y, deriv f t|
                ≤ ∫ t in x..y, |deriv f t| := intervalIntegral.abs_integral_le_integral_abs hxy
              _ ≤ ∫ t in (0 : ℝ)..1, |deriv f t| := by
                  rw [intervalIntegral.integral_of_le hxy,
                    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
                  exact setIntegral_mono_set (cont_deriv_of_cd hf).abs.integrableOn_Ioc
                    (Eventually.of_forall fun _ => abs_nonneg _)
                    (Eventually.of_forall (Ioc_subset_Ioc hx.1 hy.2))
  have hint_y : |f x| ≤ (∫ y in (0 : ℝ)..1, |f y|) + (∫ t in (0 : ℝ)..1, |deriv f t|) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (continuous_const.intervalIntegrable 0 1)
      ((hf.continuous.abs.add continuous_const).intervalIntegrable 0 1) hbound_y
    change ∫ _u in (0 : ℝ)..1, |f x| ≤
      ∫ y in (0 : ℝ)..1, (|f y| + ∫ t in (0 : ℝ)..1, |deriv f t|) at h1
    rw [intervalIntegral.integral_add (f := fun y => |f y|)
        (g := fun _ => ∫ t in (0 : ℝ)..1, |deriv f t|)
        (hf.continuous.abs.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)] at h1
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h1
    linarith
  have hcs : ∀ g : ℝ → ℝ, Continuous g →
      (∫ t in (0 : ℝ)..1, |g t|) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
    intro g hg
    let u1 : L2Ioo := smoothToL2 (fun _ => (1 : ℝ)) continuous_const
    let u2 : L2Ioo := smoothToL2 (fun t => |g t|) hg.abs
    have h1 := inner_smoothToL2 (fun _ => (1 : ℝ)) (fun t => |g t|) continuous_const hg.abs
    have hle : |(∫ t in (0 : ℝ)..1, 1 * |g t|)| ≤ ‖u1‖ * ‖u2‖ := by
      have := abs_real_inner_le_norm u1 u2
      rwa [show inner ℝ u1 u2 = ∫ t in (0 : ℝ)..1, 1 * |g t| from h1] at this
    have hsq1 : ‖u1‖ ^ 2 = 1 := by rw [norm_sq_smoothToL2]; norm_num
    have hsq2 : ‖u2‖ ^ 2 = ∫ t in (0 : ℝ)..1, |g t| ^ 2 := norm_sq_smoothToL2 _ hg.abs
    have hsq_le : (∫ t in (0 : ℝ)..1, 1 * |g t|) ^ 2 ≤ (‖u1‖ * ‖u2‖) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (norm_nonneg u1) (norm_nonneg u2))])
    rw [mul_pow, hsq1, one_mul, hsq2] at hsq_le
    simpa only [one_mul, sq_abs] using hsq_le
  have h1 := hcs f hf.continuous
  have h2 := hcs (deriv f) (cont_deriv_of_cd hf)
  have hsq_fx : (f x) ^ 2 ≤
    ((∫ y in (0 : ℝ)..1, |f y|) + (∫ t in (0 : ℝ)..1, |deriv f t|)) ^ 2 := by
    have hnn : 0 ≤ (∫ y in (0 : ℝ)..1, |f y|) + (∫ t in (0 : ℝ)..1, |deriv f t|) :=
      add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _)
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hnn])
  nlinarith [sq_nonneg ((∫ y in (0 : ℝ)..1, |f y|) - (∫ t in (0 : ℝ)..1, |deriv f t|))]

/-- If `g` is smooth and vanishes outside `(0, 1)`, then all derivatives vanish outside `(0, 1)`. -/
private lemma iteratedDeriv_eq_zero_of_notMem_Ioo {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : ∀ x, x ∉ Ioo (0 : ℝ) 1 → g x = 0) (r : ℕ) {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    iteratedDeriv r g x = 0 := by
  have hzero_lt : ∀ y < (0 : ℝ), iteratedDeriv r g y = 0 := by
    intro y hy
    have hev : g =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact hsupp z fun h => not_lt.mpr hz.le h.1
    rw [hev.iteratedDeriv_eq r]; simp
  have hzero_gt : ∀ y > (1 : ℝ), iteratedDeriv r g y = 0 := by
    intro y hy
    have hev : g =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact hsupp z fun h => not_lt.mpr hz.le h.2
    rw [hev.iteratedDeriv_eq r]; simp
  have hcont : Continuous (iteratedDeriv r g) := cont_iteratedDeriv hg r
  rcases le_or_gt x 0 with hx0 | hx0
  · rcases lt_or_eq_of_le hx0 with hlt | rfl
    · exact hzero_lt x hlt
    · exact eq_zero_of_zero_lt hcont 0 hzero_lt
  · have hx1 : 1 ≤ x := by
      by_contra hlt; exact hx ⟨hx0, not_le.mp hlt⟩
    rcases lt_or_eq_of_le hx1 with hgt | rfl
    · exact hzero_gt x hgt
    · exact eq_zero_of_zero_gt hcont 1 hzero_gt

/-- Flatness bound at `0`: if `g^{(r)}(0) = 0` for all `r`, then `|g x| ≤ M * x^m` on `[0, 1]`. -/
private lemma flat_bound_at_zero :
    ∀ (m : ℕ) {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → (∀ r, iteratedDeriv r g 0 = 0) →
      ∃ M ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M * x ^ m := by
  intro m
  induction m with
  | zero =>
    intro g hg _
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
    rw [pow_zero, mul_one]
    exact (by simpa [Real.norm_eq_abs] using hB x hx : |g x| ≤ B).trans (le_max_left B 0)
  | succ m ih =>
    intro g hg hg0
    have hdg0 : ∀ r, iteratedDeriv r (deriv g) 0 = 0 := fun r => by
      simpa [iteratedDeriv_succ'] using hg0 (r + 1)
    obtain ⟨M, hM_nn, hM⟩ := ih (cd_deriv hg) hdg0
    refine ⟨M, hM_nn, fun x hx => ?_⟩
    have hg_zero : g 0 = 0 := by simpa [iteratedDeriv_zero] using hg0 0
    have hftc : g x = ∫ t in (0 : ℝ)..x, deriv g t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
        (fun t _ => hasDerivAt_of_cd hg t) ((cont_deriv_of_cd hg).intervalIntegrable 0 x)
      linarith
    rw [hftc]
    calc |∫ t in (0 : ℝ)..x, deriv g t|
        ≤ ∫ t in (0 : ℝ)..x, |deriv g t| := intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ t in (0 : ℝ)..x, M * t ^ m := by
          refine intervalIntegral.integral_mono_on hx.1
            ((cont_deriv_of_cd hg).abs.intervalIntegrable 0 x)
            ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 x)
            fun t ht => hM t ⟨ht.1, ht.2.trans hx.2⟩
      _ = M * (x ^ (m + 1) / ((m : ℝ) + 1)) := by
          rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
            sub_zero]
      _ ≤ M * x ^ (m + 1) := by
          have h1 : x ^ (m + 1) / ((m : ℝ) + 1) ≤ x ^ (m + 1) :=
            div_le_self (pow_nonneg hx.1 _) (by linarith [Nat.cast_nonneg (α := ℝ) m])
          exact mul_le_mul_of_nonneg_left h1 hM_nn

/-- 1-step Hardy inequality on `[0, 1/2]` for smooth functions flat at `0`. -/
private lemma hardy_step_zero (s : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg0 : ∀ r, iteratedDeriv r g 0 = 0) :
    ∫ x in (0 : ℝ)..(1 / 2), (g x) ^ 2 / x ^ (2 * s + 2) ≤
      (4 / ((2 * (s : ℝ) + 1) ^ 2)) * ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * s) := by
  -- Flatness gives |g x| ≤ M * x^(s + 2) and |deriv g x| ≤ M' * x^(s + 1),
  -- so both integrands are continuous on [0, 1/2]!
  obtain ⟨M, hM_nn, hM⟩ := flat_bound_at_zero (s + 2) hg hg0
  have hdg0 : ∀ r, iteratedDeriv r (deriv g) 0 = 0 := fun r => by
    simpa [iteratedDeriv_succ'] using hg0 (r + 1)
  obtain ⟨M', hM'_nn, hM'⟩ := flat_bound_at_zero (s + 1) (cd_deriv hg) hdg0
  -- Integrability on [0, 1/2]
  have hint_L : IntervalIntegrable (fun x => (g x) ^ 2 / x ^ (2 * s + 2)) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine Integrable.mono' (g := fun _ => M ^ 2) (integrableOn_const (by simp)) ?_ ?_
    · exact (((hg.continuous.pow 2).measurable.div
        (continuous_pow (2 * s + 2)).measurable).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_pos : 0 < x := hx.1
      have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans (by norm_num)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hx.1.le _))]
      have h1 : (g x) ^ 2 ≤ (M * x ^ (s + 2)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (mul_nonneg hM_nn (pow_nonneg hx.1.le _))]; exact hM x hx_mem)
      rw [div_le_iff₀ (pow_pos hx_pos _)]
      have hpow : (M * x ^ (s + 2)) ^ 2 = M ^ 2 * x ^ (2 * s + 2) * x ^ 2 := by
        rw [mul_pow, ← pow_mul]
        have : (s + 2) * 2 = (2 * s + 2) + 2 := by omega
        rw [this, pow_add]; ring
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      calc (g x) ^ 2 ≤ M ^ 2 * x ^ (2 * s + 2) * x ^ 2 := by rwa [hpow] at h1
        _ ≤ M ^ 2 * x ^ (2 * s + 2) * 1 := by gcongr
        _ = M ^ 2 * x ^ (2 * s + 2) := mul_one _
  have hint_R : IntervalIntegrable (fun x => (deriv g x) ^ 2 / x ^ (2 * s)) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine Integrable.mono' (g := fun _ => M' ^ 2) (integrableOn_const (by simp)) ?_ ?_
    · exact (((cont_deriv_of_cd hg).pow 2).measurable.div
        (continuous_pow (2 * s)).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_pos : 0 < x := hx.1
      have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans (by norm_num)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hx.1.le _))]
      have h1 : (deriv g x) ^ 2 ≤ (M' * x ^ (s + 1)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (mul_nonneg hM'_nn (pow_nonneg hx.1.le _))]; exact hM' x hx_mem)
      rw [div_le_iff₀ (pow_pos hx_pos _)]
      have hpow : (M' * x ^ (s + 1)) ^ 2 = M' ^ 2 * x ^ (2 * s) * x ^ 2 := by
        rw [mul_pow, ← pow_mul]
        have : (s + 1) * 2 = 2 * s + 2 := by omega
        rw [this, pow_add]; ring
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      calc (deriv g x) ^ 2 ≤ M' ^ 2 * x ^ (2 * s) * x ^ 2 := by rwa [hpow] at h1
        _ ≤ M' ^ 2 * x ^ (2 * s) * 1 := by gcongr
        _ = M' ^ 2 * x ^ (2 * s) := mul_one _
  -- For every ε ∈ (0, 1/2), IBP on [ε, 1/2] gives the bound up to a vanishing boundary term!
  have hibp_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ x in ε..(1 / 2), (g x) ^ 2 / x ^ (2 * s + 2) ≤
        2 * (g ε) ^ 2 / ((2 * (s : ℝ) + 1) * ε ^ (2 * s + 1)) +
        (4 / ((2 * (s : ℝ) + 1) ^ 2)) * ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * s) := by
    intro ε hε_pos hε_lt
    let p : ℝ := 2 * (s : ℝ) + 1
    have hp_pos : 0 < p := by positivity
    -- Derivative of - 1 / (p * x^(2s+1)) is 1 / x^(2s+2) for x > 0
    have hF_deriv : ∀ x ∈ uIcc ε (1 / 2 : ℝ),
        HasDerivAt (fun y => - (p * y ^ (2 * s + 1))⁻¹) (1 / x ^ (2 * s + 2)) x := by
      intro x hx
      rw [uIcc_of_le hε_lt.le] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hε_pos hx.1
      have hden_ne : p * x ^ (2 * s + 1) ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun y => p * y ^ (2 * s + 1))
          (p * (((2 * s + 1 : ℕ) : ℝ) * x ^ (2 * s))) x :=
        (hasDerivAt_pow (2 * s + 1) x).const_mul p
      have hd2 : HasDerivAt (fun y => - (p * y ^ (2 * s + 1))⁻¹)
          (- (- (p * (((2 * s + 1 : ℕ) : ℝ) * x ^ (2 * s))) / (p * x ^ (2 * s + 1)) ^ 2)) x :=
        (hd1.inv hden_ne).neg
      have hderiv_eq : - (- (p * (((2 * s + 1 : ℕ) : ℝ) * x ^ (2 * s))) / (p * x ^ (2 * s +
        1)) ^ 2) =
          1 / x ^ (2 * s + 2) := by
        have hcast : ((2 * s + 1 : ℕ) : ℝ) = p := by push_cast; rfl
        have hpow_eq : x ^ (2 * s) * x ^ (2 * s + 2) = (x ^ (2 * s + 1)) ^ 2 := by
          rw [← pow_add, ← pow_mul]; congr 1; omega
        rw [hcast, neg_div, neg_neg]
        field_simp [hx_pos.ne', hp_pos.ne']
        linarith [hpow_eq]
      rwa [hderiv_eq] at hd2
    have hg2_deriv : ∀ x ∈ uIcc ε (1 / 2 : ℝ),
        HasDerivAt (fun y => (g y) ^ 2) (2 * g x * deriv g x) x := by
      intro x _
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_of_cd hg x).fun_pow 2
    have hcont_inv : ContinuousOn (fun x : ℝ => 1 / x ^ (2 * s + 2)) (uIcc ε (1 / 2)) := by
      rw [uIcc_of_le hε_lt.le]
      exact continuousOn_const.div (continuous_pow _).continuousOn fun x hx =>
        (pow_pos (lt_of_lt_of_le hε_pos hx.1) _).ne'
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := ε) (b := 1 / 2)
      hg2_deriv hF_deriv
      (((continuous_const.mul hg.continuous).mul (cont_deriv_of_cd hg)).intervalIntegrable ε
        (1 / 2))
      (hcont_inv.intervalIntegrable)
    have hL_eq : ∫ x in ε..(1 / 2), (g x) ^ 2 / x ^ (2 * s + 2) =
        ∫ x in ε..(1 / 2), (g x) ^ 2 * (1 / x ^ (2 * s + 2)) :=
      intervalIntegral.integral_congr fun x _ => by ring
    have hR_eq : ∫ x in ε..(1 / 2), (2 * g x * deriv g x) * (- (p * x ^ (2 * s + 1))⁻¹) =
        - ∫ x in ε..(1 / 2), (2 / p) * (g x / x ^ (s + 1)) * (deriv g x / x ^ s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hε_lt.le] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hε_pos hx.1
      have hpow : x ^ (2 * s + 1) = x ^ (s + 1) * x ^ s := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      field_simp [hx_pos.ne', hp_pos.ne']
    have hibp2 : ∫ x in ε..(1 / 2), (g x) ^ 2 / x ^ (2 * s + 2) =
        (g (1 / 2)) ^ 2 * - (p * ((1 / 2 : ℝ)) ^ (2 * s + 1))⁻¹ -
          (g ε) ^ 2 * - (p * ε ^ (2 * s + 1))⁻¹ +
        ∫ x in ε..(1 / 2), (2 / p) * (g x / x ^ (s + 1)) * (deriv g x / x ^ s) := by
      rw [hL_eq, hibp, hR_eq, sub_neg_eq_add]
    have hbd1 : (g (1 / 2)) ^ 2 * - (p * ((1 / 2 : ℝ)) ^ (2 * s + 1))⁻¹ ≤ 0 := by
      have hpos : 0 < (p * ((1 / 2 : ℝ)) ^ (2 * s + 1))⁻¹ := by positivity
      nlinarith [sq_nonneg (g (1 / 2))]
    have hbd2 : - ((g ε) ^ 2 * - (p * ε ^ (2 * s + 1))⁻¹) =
        (g ε) ^ 2 / (p * ε ^ (2 * s + 1)) := by ring
    -- Pointwise Young inequality: (2/p) * A * B ≤ (1/2) * A^2 + (2 / p^2) * B^2
    have hyoung : ∫ x in ε..(1 / 2), (2 / p) * (g x / x ^ (s + 1)) * (deriv g x / x ^ s) ≤
        (1 / 2) * (∫ x in ε..(1 / 2), (g x) ^ 2 / x ^ (2 * s + 2)) +
        (2 / p ^ 2) * (∫ x in ε..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * s)) := by
      have hc1 : ContinuousOn (fun x : ℝ => (2 / p) * (g x / x ^ (s + 1)) * (deriv g x / x ^ s))
          (uIcc ε (1 / 2)) := by
        rw [uIcc_of_le hε_lt.le]
        exact (continuousOn_const.mul (hg.continuous.continuousOn.div
          (continuous_pow _).continuousOn fun x hx =>
            (pow_pos (lt_of_lt_of_le hε_pos hx.1) _).ne')).mul
          ((cont_deriv_of_cd hg).continuousOn.div (continuous_pow _).continuousOn fun x hx =>
            (pow_pos (lt_of_lt_of_le hε_pos hx.1) _).ne')
      have hc2 : ContinuousOn (fun x : ℝ => (g x) ^ 2 / x ^ (2 * s + 2)) (uIcc ε (1 / 2)) := by
        rw [uIcc_of_le hε_lt.le]
        exact (hg.continuous.pow 2).continuousOn.div (continuous_pow _).continuousOn fun x hx =>
          (pow_pos (lt_of_lt_of_le hε_pos hx.1) _).ne'
      have hc3 : ContinuousOn (fun x : ℝ => (deriv g x) ^ 2 / x ^ (2 * s)) (uIcc ε (1 / 2)) := by
        rw [uIcc_of_le hε_lt.le]
        exact ((cont_deriv_of_cd hg).pow 2).continuousOn.div (continuous_pow _).continuousOn
          fun x hx => (pow_pos (lt_of_lt_of_le hε_pos hx.1) _).ne'
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (f := fun x => (1 / 2 : ℝ) * ((g x) ^ 2 / x ^ (2 * s + 2)))
          (g := fun x => (2 / p ^ 2) * ((deriv g x) ^ 2 / x ^ (2 * s)))
          (hc2.intervalIntegrable.const_mul _) (hc3.intervalIntegrable.const_mul _)]
      refine intervalIntegral.integral_mono_on hε_lt.le hc1.intervalIntegrable
        ((hc2.intervalIntegrable.const_mul _).add (hc3.intervalIntegrable.const_mul _))
          fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hε_pos hx.1
      have hA : (g x / x ^ (s + 1)) ^ 2 = (g x) ^ 2 / x ^ (2 * s + 2) := by
        rw [div_pow, ← pow_mul]; congr 2; omega
      have hB : (deriv g x / x ^ s) ^ 2 = (deriv g x) ^ 2 / x ^ (2 * s) := by
        rw [div_pow, ← pow_mul]; congr 2; omega
      rw [← hA, ← hB]
      have hsq := sq_nonneg ((g x / x ^ (s + 1)) * p - 2 * (deriv g x / x ^ s))
      have hp2_pos : 0 < 2 * p ^ 2 := by positivity
      have hmul : (2 / p) * (g x / x ^ (s + 1)) * (deriv g x / x ^ s) * (2 * p ^ 2) ≤
          ((1 / 2) * (g x / x ^ (s + 1)) ^ 2 + (2 / p ^ 2) * (deriv g x / x ^ s) ^ 2) *
            (2 * p ^ 2) := by
        have h1 : (2 / p) * (g x / x ^ (s + 1)) * (deriv g x / x ^ s) * (2 * p ^ 2) =
            4 * p * (g x / x ^ (s + 1)) * (deriv g x / x ^ s) := by field_simp [hp_pos.ne']; ring
        have h2 : ((1 / 2) * (g x / x ^ (s + 1)) ^ 2 + (2 / p ^ 2) * (deriv g x / x ^ s) ^ 2) *
            (2 * p ^ 2) =
            p ^ 2 * (g x / x ^ (s + 1)) ^ 2 + 4 * (deriv g x / x ^ s) ^ 2 := by
          field_simp [hp_pos.ne']; ring
        rw [h1, h2]; nlinarith
      exact le_of_mul_le_mul_right hmul hp2_pos
    have hR_mono : ∫ x in ε..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * s) ≤
        ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * s) := by
      rw [intervalIntegral.integral_of_le hε_lt.le,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_R)
        (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (by
          by_cases hx : 0 ≤ x
          · exact pow_nonneg hx _
          · exact Even.pow_nonneg (even_two_mul s) x))
        (Eventually.of_forall (Ioc_subset_Ioc_left hε_pos.le))
    have hstep : (1 / 2) * ∫ x in ε..(1 / 2), (g x) ^ 2 / x ^ (2 * s + 2) ≤
        (g ε) ^ 2 / (p * ε ^ (2 * s + 1)) +
        (2 / p ^ 2) * ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * s) := by
      have h2p2 : 0 ≤ 2 / p ^ 2 := by positivity
      have hR2 := mul_le_mul_of_nonneg_left hR_mono h2p2
      linarith [hibp2, hbd1, hbd2, hyoung, hR2]
    have h2 : 2 * ((g ε) ^ 2 / (p * ε ^ (2 * s + 1))) =
      2 * (g ε) ^ 2 / (p * ε ^ (2 * s + 1)) := by ring
    have h4 : 2 * (2 / p ^ 2) = 4 / p ^ 2 := by ring
    have hstep2 : ∫ x in ε..(1 / 2), (g x) ^ 2 / x ^ (2 * s + 2) ≤
        2 * ((g ε) ^ 2 / (p * ε ^ (2 * s + 1))) +
        2 * ((2 / p ^ 2) * ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * s)) := by
      linarith [hstep]
    rw [h2, ← mul_assoc, h4] at hstep2
    exact hstep2
  -- Pass ε → 0⁺ via ε_n = 1 / (n + 4)
  let seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  have hseq_pos : ∀ n, 0 < seq n := fun n => by positivity
  have hseq_lt : ∀ n, seq n < 1 / 2 := fun n => by
    simp only [seq]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ht_seq : Tendsto seq atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, seq, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
  have ht_L : Tendsto (fun n => ∫ x in seq n..(1 / 2), (g x) ^ 2 / x ^ (2 * s + 2))
      atTop (𝓝 (∫ x in (0 : ℝ)..(1 / 2), (g x) ^ 2 / x ^ (2 * s + 2))) := by
    let F := fun x : ℝ => (g x) ^ 2 / x ^ (2 * s + 2)
    have hF_int : IntegrableOn F (Ioc (0 : ℝ) (1 / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_L
    have heq_n : ∀ n : ℕ, ∫ x in seq n..(1 / 2), F x =
        ∫ x in Ioc (0 : ℝ) (1 / 2), (Ioi (seq n)).indicator F x := by
      intro n
      rw [intervalIntegral.integral_of_le (hseq_lt n).le, setIntegral_indicator measurableSet_Ioi]
      have hset : Ioc (seq n) (1 / 2) = Ioc (0 : ℝ) (1 / 2) ∩ Ioi (seq n) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · intro hx; exact ⟨⟨lt_trans (hseq_pos n) hx.1, hx.2⟩, hx.1⟩
        · rintro ⟨⟨_, hx2⟩, hx1⟩; exact ⟨hx1, hx2⟩
      rw [hset]
    change Tendsto (fun n => ∫ x in seq n..(1 / 2), F x) atTop
      (𝓝 (∫ x in (0 : ℝ)..(1 / 2), F x))
    simp_rw [heq_n, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine tendsto_integral_of_dominated_convergence (fun x => |F x|) ?_ hF_int.abs ?_ ?_
    · intro n
      exact hF_int.aestronglyMeasurable.indicator measurableSet_Ioi
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Ioi (seq n) <;> simp [hx, abs_nonneg]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht_seq) x hx.1
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hlt : seq n < x := by
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_pos n)] at h1
        exact h1
      exact Set.indicator_of_mem hlt F
  have ht_bd : Tendsto (fun n => 2 * (g (seq n)) ^ 2 / ((2 * (s : ℝ) + 1) * (seq n) ^ (2 * s + 1)))
      atTop (𝓝 (0 : ℝ)) := by
    have hupper : ∀ n : ℕ, 0 ≤ 2 * (g (seq n)) ^ 2 / ((2 * (s : ℝ) + 1) * (seq n) ^ (2 * s + 1)) ∧
        2 * (g (seq n)) ^ 2 / ((2 * (s : ℝ) + 1) * (seq n) ^ (2 * s + 1)) ≤
          (2 * M ^ 2 / (2 * (s : ℝ) + 1)) * (seq n) ^ 3 := by
      intro n
      have hpos := hseq_pos n
      have hmem : seq n ∈ Icc (0 : ℝ) 1 := ⟨hpos.le, (hseq_lt n).le.trans (by norm_num)⟩
      refine ⟨by positivity, ?_⟩
      have hg_sq : (g (seq n)) ^ 2 ≤ (M * (seq n) ^ (s + 2)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (mul_nonneg hM_nn (pow_nonneg hpos.le _))]; exact hM _ hmem)
      have hpow : (M * (seq n) ^ (s + 2)) ^ 2 = M ^ 2 * (seq n) ^ (2 * s + 1) * (seq n) ^ 3 := by
        rw [mul_pow, ← pow_mul]
        have : (s + 2) * 2 = (2 * s + 1) + 3 := by omega
        rw [this, pow_add]; ring
      rw [hpow] at hg_sq
      calc 2 * (g (seq n)) ^ 2 / ((2 * (s : ℝ) + 1) * (seq n) ^ (2 * s + 1))
          ≤ 2 * (M ^ 2 * (seq n) ^ (2 * s + 1) * (seq n) ^ 3) /
              ((2 * (s : ℝ) + 1) * (seq n) ^ (2 * s + 1)) := by gcongr
        _ = (2 * M ^ 2 / (2 * (s : ℝ) + 1)) * (seq n) ^ 3 := by
            field_simp [hpos.ne', (show (0 : ℝ) < 2 * (s : ℝ) + 1 by positivity).ne']
    have ht_up : Tendsto (fun n => (2 * M ^ 2 / (2 * (s : ℝ) + 1)) * (seq n) ^ 3)
        atTop (𝓝 (0 : ℝ)) := by
      simpa using (ht_seq.pow 3).const_mul (2 * M ^ 2 / (2 * (s : ℝ) + 1))
    exact squeeze_zero (fun n => (hupper n).1) (fun n => (hupper n).2) ht_up
  have ht_rhs : Tendsto (fun n =>
      2 * (g (seq n)) ^ 2 / ((2 * (s : ℝ) + 1) * (seq n) ^ (2 * s + 1)) +
      (4 / ((2 * (s : ℝ) + 1) ^ 2)) * ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * s))
      atTop (𝓝 ((4 / ((2 * (s : ℝ) + 1) ^ 2)) *
        ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * s))) := by
    simpa using ht_bd.add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto ht_L ht_rhs
    (Eventually.of_forall fun n => hibp_eps (seq n) (hseq_pos n) (hseq_lt n))

/-- Iterated Hardy inequality at `0`: for smooth `g` flat at `0`,
`∫_0^{1/2} (g(x))^2 / x^(2 * m) ≤ 4^m * ∫_0^{1/2} (g^(m)(x))^2`. -/
private lemma hardy_iterated_zero :
    ∀ (m : ℕ) {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → (∀ r, iteratedDeriv r g 0 = 0) →
      ∫ x in (0 : ℝ)..(1 / 2), (g x) ^ 2 / x ^ (2 * m) ≤
        (4 : ℝ) ^ m * ∫ x in (0 : ℝ)..(1 / 2), (iteratedDeriv m g x) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro g _ _
    simp [iteratedDeriv_zero]
  | succ m ih =>
    intro g hg hg0
    have hstep := hardy_step_zero m hg hg0
    have hdg0 : ∀ r, iteratedDeriv r (deriv g) 0 = 0 := fun r => by
      simpa [iteratedDeriv_succ'] using hg0 (r + 1)
    have hih := ih (cd_deriv hg) hdg0
    have hcoeff : 4 / ((2 * (m : ℝ) + 1) ^ 2) ≤ 4 := by
      have h1 : (1 : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      exact div_le_self (by norm_num) h1
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * m) :=
      intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
        div_nonneg (sq_nonneg _) (pow_nonneg hx.1 _)
    have heq : ∀ x, iteratedDeriv m (deriv g) x = iteratedDeriv (m + 1) g x := fun x => by
      rw [iteratedDeriv_succ']
    simp_rw [heq] at hih
    calc ∫ x in (0 : ℝ)..(1 / 2), (g x) ^ 2 / x ^ (2 * (m + 1))
        = ∫ x in (0 : ℝ)..(1 / 2), (g x) ^ 2 / x ^ (2 * m + 2) := rfl
      _ ≤ (4 / ((2 * (m : ℝ) + 1) ^ 2)) *
            ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * m) := hstep
      _ ≤ 4 * ∫ x in (0 : ℝ)..(1 / 2), (deriv g x) ^ 2 / x ^ (2 * m) :=
          mul_le_mul_of_nonneg_right hcoeff hnn
      _ ≤ 4 * ((4 : ℝ) ^ m * ∫ x in (0 : ℝ)..(1 / 2), (iteratedDeriv (m + 1) g x) ^ 2) :=
          mul_le_mul_of_nonneg_left hih (by norm_num)
      _ = (4 : ℝ) ^ (m + 1) * ∫ x in (0 : ℝ)..(1 / 2), (iteratedDeriv (m + 1) g x) ^ 2 := by
          rw [pow_succ']; ring

/-- Iterated Hardy inequality at `1`: for smooth `g` flat at `1`,
`∫_{1/2}^1 (g(x))^2 / (1 - x)^(2 * m) ≤ 4^m * ∫_{1/2}^1 (g^(m)(x))^2`. -/
private lemma hardy_iterated_one (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg1 : ∀ r, iteratedDeriv r g 1 = 0) :
    ∫ x in (1 / 2 : ℝ)..1, (g x) ^ 2 / (1 - x) ^ (2 * m) ≤
      (4 : ℝ) ^ m * ∫ x in (1 / 2 : ℝ)..1, (iteratedDeriv m g x) ^ 2 := by
  let gRev : ℝ → ℝ := fun y => g (1 - y)
  have hgRev : ContDiff ℝ (⊤ : ℕ∞) gRev := hg.comp (contDiff_const.sub contDiff_id)
  have hgRev0 : ∀ r, iteratedDeriv r gRev 0 = 0 := fun r => by
    rw [iteratedDeriv_comp_one_sub hg r 0, sub_zero, hg1 r, mul_zero]
  have h := hardy_iterated_zero m hgRev hgRev0
  have hL : ∫ x in (1 / 2 : ℝ)..1, (g x) ^ 2 / (1 - x) ^ (2 * m) =
      ∫ y in (0 : ℝ)..(1 / 2), (gRev y) ^ 2 / y ^ (2 * m) := by
    have hcv := intervalIntegral.integral_comp_sub_left
      (fun t => (g t) ^ 2 / (1 - t) ^ (2 * m)) (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    norm_num at hcv
    rw [← hcv]
  have hR : ∫ x in (1 / 2 : ℝ)..1, (iteratedDeriv m g x) ^ 2 =
      ∫ y in (0 : ℝ)..(1 / 2), (iteratedDeriv m gRev y) ^ 2 := by
    have hcv := intervalIntegral.integral_comp_sub_left
      (fun t => (iteratedDeriv m g t) ^ 2) (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    norm_num at hcv
    rw [← hcv]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [iteratedDeriv_comp_one_sub hg m y, mul_pow, ← pow_mul, mul_comm m 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [hL, hR]
  exact h

/-! ### Section 5: Graded smooth spaces & Real Fourier equivalence `SmoothPer ≃ RapidSeq` -/

private abbrev SmoothIcc : Type :=
  {f : ℝ → ℝ // ContDiff ℝ (⊤ : ℕ∞) f}

private abbrev SmoothZero : Type :=
  {f : ℝ → ℝ // ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x, x ∉ Ioo (0 : ℝ) 1 → f x = 0}

private abbrev SmoothPer : Type :=
  {u : ℝ → ℝ // ContDiff ℝ (⊤ : ℕ∞) u ∧ Function.Periodic u 2}

private abbrev RapidSeq : Type :=
  {s : ℕ → ℝ // ∀ k : ℕ, Summable (fun n : ℕ => (((n : ℝ) + 1) ^ k * s n) ^ 2)}

private noncomputable def normA (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2

private noncomputable def normC (k : ℕ) (u : ℝ → ℝ) : ℝ :=
  ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..2, (iteratedDeriv r.val u x) ^ 2

private noncomputable def normS (k : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, (((n : ℝ) + 1) ^ k * s n) ^ 2

private lemma normA_nonneg (k : ℕ) (f : ℝ → ℝ) : 0 ≤ normA k f :=
  Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _

private lemma normC_nonneg (k : ℕ) (u : ℝ → ℝ) : 0 ≤ normC k u :=
  Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _

private lemma normS_nonneg (k : ℕ) (s : ℕ → ℝ) : 0 ≤ normS k s :=
  tsum_nonneg fun _ => sq_nonneg _

private lemma normA_eq_norm_sq_smoothToSob (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    normA k f = ‖smoothToSob k f hf‖ ^ 2 :=
  (norm_sq_smoothToSob k f hf).symm

/-- Real orthonormal Fourier basis on `[0, 2]`. -/
private def fFreq (n : ℕ) : ℕ := (n + 1) / 2

private noncomputable def fBasis (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 / Real.sqrt 2
  else if (n - 1) % 2 = 0 then Real.cos ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * x)
  else Real.sin ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * x)

private lemma fBasis_zero (x : ℝ) : fBasis 0 x = 1 / Real.sqrt 2 := by
  simp [fBasis]

private lemma fBasis_odd (m : ℕ) (x : ℝ) :
    fBasis (2 * m + 1) x = Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x) := by
  have h1 : 2 * m + 1 ≠ 0 := by omega
  have h2 : (2 * m + 1 - 1) % 2 = 0 := by omega
  have h3 : (2 * m + 1 - 1) / 2 = m := by omega
  simp only [fBasis, h1, ↓reduceIte, h2, h3]

private lemma fBasis_even (m : ℕ) (x : ℝ) :
    fBasis (2 * m + 2) x = Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * x) := by
  have h1 : 2 * m + 2 ≠ 0 := by omega
  have h2 : (2 * m + 2 - 1) % 2 ≠ 0 := by omega
  have h3 : (2 * m + 2 - 1) / 2 = m := by omega
  simp only [fBasis, h1, ↓reduceIte, h2, h3]

private lemma contDiff_fBasis (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fBasis n) := by
  by_cases h0 : n = 0
  · subst h0
    have : fBasis 0 = fun _ => 1 / Real.sqrt 2 := funext fBasis_zero
    rw [this]; exact contDiff_const
  · by_cases h1 : (n - 1) % 2 = 0
    · have : fBasis n = fun x => Real.cos ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * x) := by
        ext x; simp [fBasis, h0, h1]
      rw [this]; exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    · have : fBasis n = fun x => Real.sin ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * x) := by
        ext x; simp [fBasis, h0, h1]
      rw [this]; exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private lemma periodic_fBasis (n : ℕ) : Function.Periodic (fBasis n) 2 := by
  intro x
  by_cases h0 : n = 0
  · subst h0; simp [fBasis]
  · by_cases h1 : (n - 1) % 2 = 0
    · simp only [fBasis, h0, ↓reduceIte, h1]
      have h : ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * (x + 2)) =
          ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * x) +
            (((n - 1) / 2 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [h]; exact Real.cos_add_nat_mul_two_pi _ _
    · simp only [fBasis, h0, ↓reduceIte, h1]
      have h : ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * (x + 2)) =
          ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * x) +
            (((n - 1) / 2 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [h]; exact Real.sin_add_nat_mul_two_pi _ _

private lemma abs_iteratedDeriv_cos_sin (a : ℝ) :
    ∀ (r : ℕ) (x : ℝ),
      |iteratedDeriv r (fun y => Real.cos (a * y)) x| ≤ |a| ^ r ∧
      |iteratedDeriv r (fun y => Real.sin (a * y)) x| ≤ |a| ^ r := by
  intro r
  induction r with
  | zero =>
    intro x
    simp only [iteratedDeriv_zero, pow_zero]
    exact ⟨Real.abs_cos_le_one _, Real.abs_sin_le_one _⟩
  | succ r ih =>
    intro x
    have hd_cos : deriv (fun y => Real.cos (a * y)) = fun y => (-a) * Real.sin (a * y) := by
      ext y
      have h : HasDerivAt (fun z => Real.cos (a * z)) (- Real.sin (a * y) * (a * 1)) y :=
        (Real.hasDerivAt_cos (a * y)).comp y ((hasDerivAt_id y).const_mul a)
      rw [h.deriv]; ring
    have hd_sin : deriv (fun y => Real.sin (a * y)) = fun y => a * Real.cos (a * y) := by
      ext y
      have h : HasDerivAt (fun z => Real.sin (a * z)) (Real.cos (a * y) * (a * 1)) y :=
        (Real.hasDerivAt_sin (a * y)).comp y ((hasDerivAt_id y).const_mul a)
      rw [h.deriv]; ring
    have hcd_sin : ContDiff ℝ (⊤ : ℕ∞) (fun y => Real.sin (a * y)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hcd_cos : ContDiff ℝ (⊤ : ℕ∞) (fun y => Real.cos (a * y)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    constructor
    · rw [iteratedDeriv_succ', hd_cos]
      have hsm : (fun y => (-a) * Real.sin (a * y)) = (-a) • (fun y => Real.sin (a * y)) := rfl
      rw [hsm, iteratedDeriv_const_smul (hcd_sin.contDiffAt.of_le (nat_le_top_withTop _)),
        smul_eq_mul, abs_mul, abs_neg, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih x).2 (abs_nonneg a)
    · rw [iteratedDeriv_succ', hd_sin]
      have hsm : (fun y => a * Real.cos (a * y)) = a • (fun y => Real.cos (a * y)) := rfl
      rw [hsm, iteratedDeriv_const_smul (hcd_cos.contDiffAt.of_le (nat_le_top_withTop _)),
        smul_eq_mul, abs_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih x).1 (abs_nonneg a)

private lemma abs_iteratedDeriv_fBasis_le (n r : ℕ) (x : ℝ) :
    |iteratedDeriv r (fBasis n) x| ≤ (Real.pi * ((n : ℝ) + 1)) ^ r := by
  by_cases h0 : n = 0
  · subst h0
    have hf0 : fBasis 0 = fun _ => 1 / Real.sqrt 2 := funext fBasis_zero
    cases r with
    | zero =>
      simp only [iteratedDeriv_zero, fBasis_zero, pow_zero, abs_div, abs_one,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    | succ r =>
      have : iteratedDeriv (r + 1) (fBasis 0) x = 0 := by
        rw [hf0, iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ => 1 / Real.sqrt 2) = fun _ => (0 : ℝ) :=
          funext fun _ => deriv_const _ _
        rw [hd0]; simp
      rw [this, abs_zero]
      positivity
  · have ha_le' : |((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi)| ≤ Real.pi * ((n : ℝ) + 1) := by
      have hpos : 0 < ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi) := by positivity
      rw [abs_of_pos hpos]
      have hle : (((n - 1) / 2 + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (n - 1) / 2 + 1 ≤ n + 1)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at hle
      nlinarith [Real.pi_pos]
    by_cases h1 : (n - 1) % 2 = 0
    · have hf : fBasis n = fun y => Real.cos ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * y) := by
        ext y; simp [fBasis, h0, h1]
      rw [hf]
      exact ((abs_iteratedDeriv_cos_sin _ r x).1).trans
        (pow_le_pow_left₀ (abs_nonneg _) ha_le' r)
    · have hf : fBasis n = fun y => Real.sin ((((n - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * y) := by
        ext y; simp [fBasis, h0, h1]
      rw [hf]
      exact ((abs_iteratedDeriv_cos_sin _ r x).2).trans
        (pow_le_pow_left₀ (abs_nonneg _) ha_le' r)

private noncomputable def fCoeff (u : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..2, u x * fBasis n x

private noncomputable def fSynth (s : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, s n * fBasis n x

/-- Orthonormality of `fBasis` on `[0, 2]`. -/
private lemma integral_cos_mul_pi (k : ℕ) (hk : 0 < k) :
    ∫ x in (0 : ℝ)..2, Real.cos ((k : ℝ) * Real.pi * x) = 0 := by
  have hk_ne : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') Real.pi_ne_zero
  have hd : ∀ x ∈ uIcc (0 : ℝ) 2,
      HasDerivAt (fun y => Real.sin ((k : ℝ) * Real.pi * y) / ((k : ℝ) * Real.pi))
        (Real.cos ((k : ℝ) * Real.pi * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y => Real.sin ((k : ℝ) * Real.pi * y) / ((k : ℝ) * Real.pi))
        (Real.cos ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi * 1) / ((k : ℝ) * Real.pi)) x :=
      ((Real.hasDerivAt_sin ((k : ℝ) * Real.pi * x)).comp x
        ((hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi))).div_const ((k : ℝ) * Real.pi)
    refine h1.congr_deriv ?_
    field_simp [hk_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 2)]
  have h2 : Real.sin ((k : ℝ) * Real.pi * 2) = 0 := by
    rw [show (k : ℝ) * Real.pi * 2 = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  simp [h2]

private lemma integral_sin_mul_pi (k : ℕ) (hk : 0 < k) :
    ∫ x in (0 : ℝ)..2, Real.sin ((k : ℝ) * Real.pi * x) = 0 := by
  have hk_ne : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') Real.pi_ne_zero
  have hd : ∀ x ∈ uIcc (0 : ℝ) 2,
      HasDerivAt (fun y => - Real.cos ((k : ℝ) * Real.pi * y) / ((k : ℝ) * Real.pi))
        (Real.sin ((k : ℝ) * Real.pi * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y => - Real.cos ((k : ℝ) * Real.pi * y) / ((k : ℝ) * Real.pi))
        (- (- Real.sin ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi * 1)) / ((k : ℝ) *
          Real.pi)) x :=
      (((Real.hasDerivAt_cos ((k : ℝ) * Real.pi * x)).comp x
        ((hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi))).neg).div_const ((k : ℝ) * Real.pi)
    refine h1.congr_deriv ?_
    field_simp [hk_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 2)]
  have h2 : Real.cos ((k : ℝ) * Real.pi * 2) = 1 := by
    rw [show (k : ℝ) * Real.pi * 2 = 0 + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  simp [h2]

private lemma fCoeff_fBasis (n m : ℕ) :
    fCoeff (fBasis n) m = if n = m then 1 else 0 := by
  unfold fCoeff
  -- Reduce to cases on n and m using product-to-sum formulas
  have hcos_cos : ∀ a b : ℕ, 0 < a → 0 < b →
      ∫ x in (0 : ℝ)..2, Real.cos ((a : ℝ) * Real.pi * x) * Real.cos ((b : ℝ) * Real.pi * x) =
        if a = b then 1 else 0 := by
    intro a b ha hb
    have hprod : ∀ x, Real.cos ((a : ℝ) * Real.pi * x) * Real.cos ((b : ℝ) * Real.pi * x) =
        (1 / 2 : ℝ) * (Real.cos (((a + b : ℕ) : ℝ) * Real.pi * x) +
          Real.cos ((((a : ℝ) - (b : ℝ)) * Real.pi) * x)) := by
      intro x
      have h1 := Real.cos_add ((a : ℝ) * Real.pi * x) ((b : ℝ) * Real.pi * x)
      have h2 := Real.cos_sub ((a : ℝ) * Real.pi * x) ((b : ℝ) * Real.pi * x)
      have ha1 : (a : ℝ) * Real.pi * x + (b : ℝ) * Real.pi * x =
          ((a + b : ℕ) : ℝ) * Real.pi * x := by push_cast; ring
      have ha2 : (a : ℝ) * Real.pi * x - (b : ℝ) * Real.pi * x =
          ((a : ℝ) - (b : ℝ)) * Real.pi * x := by ring
      rw [ha1] at h1
      rw [ha2] at h2
      linarith
    simp_rw [hprod, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add
      (f := fun x => Real.cos (((a + b : ℕ) : ℝ) * Real.pi * x))
      (g := fun x => Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * x))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 2)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 2),
      integral_cos_mul_pi (a + b) (by omega), zero_add]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hsym : ∀ x, Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * x) =
            Real.cos (((b - a : ℕ) : ℝ) * Real.pi * x) := fun x => by
          rw [← Real.cos_neg]
          congr 1
          have : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hlt)
          rw [this]; ring
        simp_rw [hsym, integral_cos_mul_pi (b - a) (by omega), mul_zero]
      · have hsym : ∀ x, Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * x) =
            Real.cos (((a - b : ℕ) : ℝ) * Real.pi * x) := fun x => by
          congr 1
          have : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub (le_of_lt hgt)
          rw [this]
        simp_rw [hsym, integral_cos_mul_pi (a - b) (by omega), mul_zero]
  have hsin_sin : ∀ a b : ℕ, 0 < a → 0 < b →
      ∫ x in (0 : ℝ)..2, Real.sin ((a : ℝ) * Real.pi * x) * Real.sin ((b : ℝ) * Real.pi * x) =
        if a = b then 1 else 0 := by
    intro a b ha hb
    have hprod : ∀ x, Real.sin ((a : ℝ) * Real.pi * x) * Real.sin ((b : ℝ) * Real.pi * x) =
        (1 / 2 : ℝ) * (Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * x) -
          Real.cos (((a + b : ℕ) : ℝ) * Real.pi * x)) := by
      intro x
      have h1 := Real.cos_add ((a : ℝ) * Real.pi * x) ((b : ℝ) * Real.pi * x)
      have h2 := Real.cos_sub ((a : ℝ) * Real.pi * x) ((b : ℝ) * Real.pi * x)
      have ha1 : (a : ℝ) * Real.pi * x + (b : ℝ) * Real.pi * x =
          ((a + b : ℕ) : ℝ) * Real.pi * x := by push_cast; ring
      have ha2 : (a : ℝ) * Real.pi * x - (b : ℝ) * Real.pi * x =
          ((a : ℝ) - (b : ℝ)) * Real.pi * x := by ring
      rw [ha1] at h1
      rw [ha2] at h2
      linarith
    simp_rw [hprod, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub
      (f := fun x => Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * x))
      (g := fun x => Real.cos (((a + b : ℕ) : ℝ) * Real.pi * x))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 2)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 2),
      integral_cos_mul_pi (a + b) (by omega), sub_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hsym : ∀ x, Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * x) =
            Real.cos (((b - a : ℕ) : ℝ) * Real.pi * x) := fun x => by
          rw [← Real.cos_neg]; congr 1
          rw [Nat.cast_sub (le_of_lt hlt)]; ring
        simp_rw [hsym, integral_cos_mul_pi (b - a) (by omega), mul_zero]
      · have hsym : ∀ x, Real.cos (((a : ℝ) - (b : ℝ)) * Real.pi * x) =
            Real.cos (((a - b : ℕ) : ℝ) * Real.pi * x) := fun x => by
          congr 1; rw [Nat.cast_sub (le_of_lt hgt)]
        simp_rw [hsym, integral_cos_mul_pi (a - b) (by omega), mul_zero]
  have hcos_sin : ∀ a b : ℕ, 0 < a → 0 < b →
      ∫ x in (0 : ℝ)..2, Real.cos ((a : ℝ) * Real.pi * x) * Real.sin ((b : ℝ) * Real.pi * x) =
        0 := by
    intro a b ha hb
    have hprod : ∀ x, Real.cos ((a : ℝ) * Real.pi * x) * Real.sin ((b : ℝ) * Real.pi * x) =
        (1 / 2 : ℝ) * (Real.sin (((a + b : ℕ) : ℝ) * Real.pi * x) -
          Real.sin (((a : ℝ) - (b : ℝ)) * Real.pi * x)) := by
      intro x
      have h1 := Real.sin_add ((a : ℝ) * Real.pi * x) ((b : ℝ) * Real.pi * x)
      have h2 := Real.sin_sub ((a : ℝ) * Real.pi * x) ((b : ℝ) * Real.pi * x)
      have ha1 : (a : ℝ) * Real.pi * x + (b : ℝ) * Real.pi * x =
          ((a + b : ℕ) : ℝ) * Real.pi * x := by push_cast; ring
      have ha2 : (a : ℝ) * Real.pi * x - (b : ℝ) * Real.pi * x =
          ((a : ℝ) - (b : ℝ)) * Real.pi * x := by ring
      rw [ha1] at h1
      rw [ha2] at h2
      linarith
    simp_rw [hprod, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub
      (f := fun x => Real.sin (((a + b : ℕ) : ℝ) * Real.pi * x))
      (g := fun x => Real.sin (((a : ℝ) - (b : ℝ)) * Real.pi * x))
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 2)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 2),
      integral_sin_mul_pi (a + b) (by omega), zero_sub]
    by_cases hab : a = b
    · subst hab; simp
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hsym : ∀ x, Real.sin (((a : ℝ) - (b : ℝ)) * Real.pi * x) =
            - Real.sin (((b - a : ℕ) : ℝ) * Real.pi * x) := fun x => by
          rw [← Real.sin_neg]; congr 1
          rw [Nat.cast_sub (le_of_lt hlt)]; ring
        simp_rw [hsym, intervalIntegral.integral_neg, integral_sin_mul_pi (b - a) (by omega)]
        simp
      · have hsym : ∀ x, Real.sin (((a : ℝ) - (b : ℝ)) * Real.pi * x) =
            Real.sin (((a - b : ℕ) : ℝ) * Real.pi * x) := fun x => by
          congr 1; rw [Nat.cast_sub (le_of_lt hgt)]
        simp_rw [hsym, integral_sin_mul_pi (a - b) (by omega)]
        simp
  cases n with
  | zero =>
    cases m with
    | zero =>
      simp only [fBasis_zero, ↓reduceIte]
      have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [mul_comm, ← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
      simp_rw [hsq]
      norm_num
    | succ m =>
      have hm0 : m + 1 ≠ 0 := by omega
      simp only [Nat.zero_ne_add_one, ↓reduceIte, fBasis, hm0, Nat.add_sub_cancel]
      by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte]
        rw [intervalIntegral.integral_const_mul, integral_cos_mul_pi _ (by omega), mul_zero]
      · simp only [hm, ↓reduceIte]
        rw [intervalIntegral.integral_const_mul, integral_sin_mul_pi _ (by omega), mul_zero]
  | succ n =>
    cases m with
    | zero =>
      have hn0 : n + 1 ≠ 0 := by omega
      simp only [↓reduceIte, fBasis, hn0, Nat.add_sub_cancel]
      by_cases hn : n % 2 = 0
      · simp only [hn, ↓reduceIte]
        rw [intervalIntegral.integral_mul_const, integral_cos_mul_pi _ (by omega), zero_mul]
      · simp only [hn, ↓reduceIte]
        rw [intervalIntegral.integral_mul_const, integral_sin_mul_pi _ (by omega), zero_mul]
    | succ m =>
      have hn0 : n + 1 ≠ 0 := by omega
      have hm0 : m + 1 ≠ 0 := by omega
      simp only [fBasis, hn0, hm0, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hn : n % 2 = 0 <;> by_cases hm : m % 2 = 0
      · simp only [hn, hm, ↓reduceIte]
        rw [hcos_cos _ _ (by omega) (by omega)]
        by_cases h : n = m
        · subst h; simp
        · have hne2 : n / 2 ≠ m / 2 := by omega
          simp [h, hne2]
      · simp only [hn, hm, ↓reduceIte]
        have hne : n + 1 ≠ m + 1 := by omega
        simp only [hne, ↓reduceIte]
        exact hcos_sin _ _ (by omega) (by omega)
      · simp only [hn, hm, ↓reduceIte]
        have hne : n + 1 ≠ m + 1 := by omega
        simp only [hne, ↓reduceIte]
        have hcomm : ∀ x, Real.sin (((n / 2 + 1 : ℕ) : ℝ) * Real.pi * x) *
            Real.cos (((m / 2 + 1 : ℕ) : ℝ) * Real.pi * x) =
            Real.cos (((m / 2 + 1 : ℕ) : ℝ) * Real.pi * x) *
            Real.sin (((n / 2 + 1 : ℕ) : ℝ) * Real.pi * x) := fun _ => mul_comm _ _
        simp_rw [hcomm]
        exact hcos_sin _ _ (by omega) (by omega)
      · simp only [hn, hm, ↓reduceIte]
        rw [hsin_sin _ _ (by omega) (by omega)]
        by_cases h : n = m
        · subst h; simp
        · have hne2 : n / 2 ≠ m / 2 := by omega
          simp [h, hne2]

/-- Parseval identity for the real Fourier basis on `[0, 2]`. -/
private lemma parseval_fCoeff {u : ℝ → ℝ} (hu : Continuous u) :
    Summable (fun n : ℕ => (fCoeff u n) ^ 2) ∧
      ∑' n : ℕ, (fCoeff u n) ^ 2 = ∫ x in (0 : ℝ)..2, (u x) ^ 2 := by
  let uC : ℝ → ℂ := fun x => (u x : ℂ)
  have huC_memLp : MemLp uC 2 (volume.restrict (Ioc (0 : ℝ) 2)) := by
    have hcont : Continuous uC := Complex.continuous_ofReal.comp hu
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 2)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable B
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hB x (Ioc_subset_Icc_self hx))
  have hpars := tsum_sq_fourierCoeffOn (zero_lt_two (α := ℝ)) huC_memLp
  have hsum_Z : Summable (fun k : ℤ => ‖fourierCoeffOn (zero_lt_two (α := ℝ)) uC k‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn (zero_lt_two (α := ℝ)) huC_memLp).summable
  have hrhs_eq : ((2 : ℝ) - 0)⁻¹ • ∫ x in (0 : ℝ)..2, ‖uC x‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..2, (u x) ^ 2 := by
    simp only [uC, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero, smul_eq_mul, one_div]
  rw [hrhs_eq] at hpars
  -- Express ‖fourierCoeffOn uC k‖² in terms of fCoeff u
  have hc_eval : ∀ k : ℤ,
      fourierCoeffOn (zero_lt_two (α := ℝ)) uC k =
        (1 / 2 : ℝ) • ((∫ x in (0 : ℝ)..2, u x * Real.cos ((k : ℝ) * Real.pi * x) : ℝ) -
          (∫ x in (0 : ℝ)..2, u x * Real.sin ((k : ℝ) * Real.pi * x) : ℝ) * Complex.I) := by
    intro k
    rw [fourierCoeffOn_eq_integral uC k (zero_lt_two (α := ℝ))]
    simp only [sub_zero]
    congr 1
    trans (∫ x in (0 : ℝ)..2, (((u x * Real.cos ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) -
        ((u x * Real.sin ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) * Complex.I))
    · refine intervalIntegral.integral_congr fun x _ => ?_
      rw [smul_eq_mul, fourier_coe_apply]
      have hexp : (2 * (Real.pi : ℂ) * Complex.I * ↑(-k) * ↑x / (((2 : ℝ) - 0 : ℝ) : ℂ)) =
          (((- ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.exp_mul_I]
      have hcos : Complex.cos (((- ((k : ℝ) * Real.pi * x) : ℝ) : ℂ)) =
          ((Real.cos ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cos, Real.cos_neg]
      have hsin : Complex.sin (((- ((k : ℝ) * Real.pi * x) : ℝ) : ℂ)) =
          ((- Real.sin ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sin, Real.sin_neg]
      rw [hcos, hsin]
      dsimp only [uC]
      push_cast; ring
    · have hi1 : IntervalIntegrable
          (fun x : ℝ => ((u x * Real.cos ((k : ℝ) * Real.pi * x) : ℝ) : ℂ)) volume 0 2 :=
        (Complex.continuous_ofReal.comp
          (hu.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)))).intervalIntegrable
            0 2
      have hi2 : IntervalIntegrable
          (fun x : ℝ => ((u x * Real.sin ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) * Complex.I)
          volume 0 2 :=
        ((Complex.continuous_ofReal.comp
          (hu.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul
          continuous_const).intervalIntegrable 0 2
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hc0 : 2 * ‖fourierCoeffOn (zero_lt_two (α := ℝ)) uC 0‖ ^ 2 = (fCoeff u 0) ^ 2 := by
    rw [hc_eval 0]
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      intervalIntegral.integral_zero, Complex.ofReal_zero, zero_mul, sub_zero,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    unfold fCoeff
    simp only [fBasis_zero, intervalIntegral.integral_mul_const]
    rw [mul_pow]
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq2]
    ring
  have hcm : ∀ m : ℕ,
      2 * (‖fourierCoeffOn (zero_lt_two (α := ℝ)) uC ((m + 1 : ℕ) : ℤ)‖ ^ 2 +
           ‖fourierCoeffOn (zero_lt_two (α := ℝ)) uC (- ((m + 1 : ℕ) : ℤ))‖ ^ 2) =
        (fCoeff u (2 * m + 1)) ^ 2 + (fCoeff u (2 * m + 2)) ^ 2 := by
    intro m
    have hnorm_sub : ∀ A B : ℝ, ‖((1 / 2 : ℝ) • ((A : ℂ) - (B : ℂ) * Complex.I))‖ ^ 2 =
        (1 / 4 : ℝ) * (A ^ 2 + B ^ 2) := by
      intro A B
      have h1 : ((1 / 2 : ℝ) • ((A : ℂ) - (B : ℂ) * Complex.I)) =
          (((1 / 2 : ℝ) * A : ℝ) : ℂ) + ((-(1 / 2 : ℝ) * B : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
          Complex.ofReal_mul, Complex.ofReal_neg]
        ring
      rw [h1, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, Complex.add_im, Complex.mul_im]
      ring
    have hp := hc_eval ((m + 1 : ℕ) : ℤ)
    have hn := hc_eval (- ((m + 1 : ℕ) : ℤ))
    have hcos_neg : ∀ x, Real.cos (((- ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi * x) =
        Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x) := fun x => by
      push_cast; rw [show -((m : ℝ) + 1) * Real.pi * x = -(((m : ℝ) + 1) * Real.pi * x) by ring,
        Real.cos_neg]
    have hsin_neg : ∀ x, Real.sin (((- ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi * x) =
        - Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * x) := fun x => by
      push_cast; rw [show -((m : ℝ) + 1) * Real.pi * x = -(((m : ℝ) + 1) * Real.pi * x) by ring,
        Real.sin_neg]
    rw [hp, hn, hnorm_sub, hnorm_sub]
    have hA : ∫ x in (0 : ℝ)..2, u x * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x) =
        fCoeff u (2 * m + 1) := by
      unfold fCoeff; simp_rw [fBasis_odd]
    have hB : ∫ x in (0 : ℝ)..2, u x * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * x) =
        fCoeff u (2 * m + 2) := by
      unfold fCoeff; simp_rw [fBasis_even]
    have hAn : ∫ x in (0 : ℝ)..2, u x * Real.cos (((- ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi * x) =
        fCoeff u (2 * m + 1) := by
      simp_rw [hcos_neg]; exact hA
    have hBn : ∫ x in (0 : ℝ)..2, u x * Real.sin (((- ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi * x) =
        - fCoeff u (2 * m + 2) := by
      simp_rw [hsin_neg, mul_neg, intervalIntegral.integral_neg, hB]
    have hAp : ∫ x in (0 : ℝ)..2, u x * Real.cos (((((m + 1 : ℕ) : ℤ) : ℝ)) * Real.pi * x) =
        fCoeff u (2 * m + 1) := by simpa using hA
    have hBp : ∫ x in (0 : ℝ)..2, u x * Real.sin (((((m + 1 : ℕ) : ℤ) : ℝ)) * Real.pi * x) =
        fCoeff u (2 * m + 2) := by simpa using hB
    rw [hAp, hBp, hAn, hBn]; ring
  -- Bijection b : ℕ ≃ ℤ pairing 2m+1 ↔ +(m+1) and 2m+2 ↔ -(m+1)
  let b : ℕ ≃ ℤ :=
    { toFun := fun n =>
        match n with
        | 0 => 0
        | k + 1 => if k % 2 = 0 then ((k / 2 + 1 : ℕ) : ℤ) else - ((k / 2 + 1 : ℕ) : ℤ)
      invFun := fun z =>
        if z = 0 then 0
        else if 0 < z then 2 * (z.toNat - 1) + 1
        else 2 * ((-z).toNat - 1) + 2
      left_inv := fun n => by
        cases n with
        | zero => simp
        | succ k =>
          dsimp only
          split_ifs with h1 h2 h3 <;> omega
      right_inv := fun z => by
        by_cases hz0 : z = 0
        · simp [hz0]
        · by_cases hz : 0 < z
          · simp only [hz0, ↓reduceIte, hz]
            have h1 : (2 * (z.toNat - 1)) % 2 = 0 := by omega
            have h2 : (2 * (z.toNat - 1)) / 2 + 1 = z.toNat := by omega
            change (if (2 * (z.toNat - 1)) % 2 = 0 then (((2 * (z.toNat - 1)) / 2 + 1 : ℕ) : ℤ)
              else - (((2 * (z.toNat - 1)) / 2 + 1 : ℕ) : ℤ)) = z
            rw [h1, if_pos rfl, h2]
            exact Int.toNat_of_nonneg (le_of_lt hz)
          · simp only [hz0, ↓reduceIte, hz]
            have hneg : 0 < -z := by omega
            have h1 : (2 * ((-z).toNat - 1) + 1) % 2 = 1 := by omega
            have h2 : (2 * ((-z).toNat - 1) + 1) / 2 + 1 = (-z).toNat := by omega
            change (if (2 * ((-z).toNat - 1) + 1) % 2 = 0 then
                (((2 * ((-z).toNat - 1) + 1) / 2 + 1 : ℕ) : ℤ)
              else - (((2 * ((-z).toNat - 1) + 1) / 2 + 1 : ℕ) : ℤ)) = z
            rw [h1, if_neg (by omega), h2, Int.toNat_of_nonneg (le_of_lt hneg), neg_neg] }
  let g : ℕ → ℝ := fun n => 2 * ‖fourierCoeffOn (zero_lt_two (α := ℝ)) uC (b n)‖ ^ 2
  have hg_sum : Summable g := (hsum_Z.comp_injective b.injective).mul_left 2
  have hg_tsum : ∑' n : ℕ, g n = ∫ x in (0 : ℝ)..2, (u x) ^ 2 := by
    have h1 : ∑' n : ℕ, g n = 2 * ∑' k : ℤ, ‖fourierCoeffOn (zero_lt_two (α := ℝ)) uC k‖ ^ 2 := by
      simp only [g, tsum_mul_left]
      congr 1
      exact b.tsum_eq (fun k => ‖fourierCoeffOn (zero_lt_two (α := ℝ)) uC k‖ ^ 2)
    rw [h1, hpars]; ring
  have hodd_eq : ∀ N : ℕ,
      ∑ n ∈ Finset.range (2 * N + 1), (fCoeff u n) ^ 2 =
        ∑ n ∈ Finset.range (2 * N + 1), g n := by
    intro N
    induction N with
    | zero =>
      simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, g]
      exact hc0.symm
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega]
      conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [ih]
      have hb1 : b (2 * N + 1) = ((N + 1 : ℕ) : ℤ) := by
        change (if (2 * N) % 2 = 0 then (((2 * N) / 2 + 1 : ℕ) : ℤ) else _) = _
        have h1 : (2 * N) % 2 = 0 := by omega
        have h2 : (2 * N) / 2 = N := by omega
        rw [h1, if_pos rfl, h2]
      have hb2 : b (2 * N + 2) = - ((N + 1 : ℕ) : ℤ) := by
        change (if (2 * N + 1) % 2 = 0 then _ else - (((2 * N + 1) / 2 + 1 : ℕ) : ℤ)) = _
        have h1 : (2 * N + 1) % 2 = 1 := by omega
        have h2 : (2 * N + 1) / 2 = N := by omega
        rw [h1, if_neg (by omega), h2]
      have hpair := hcm N
      simp only [g, hb1, hb2]
      linarith
  have hsum_f : Summable (fun n : ℕ => (fCoeff u n) ^ 2) := by
    refine summable_of_sum_range_le (c := ∫ x in (0 : ℝ)..2,
      (u x) ^ 2) (fun _ => sq_nonneg _) fun M => ?_
    calc ∑ n ∈ Finset.range M, (fCoeff u n) ^ 2
        ≤ ∑ n ∈ Finset.range (2 * M + 1), (fCoeff u n) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => sq_nonneg _
      _ = ∑ n ∈ Finset.range (2 * M + 1), g n := hodd_eq M
      _ ≤ ∑' n : ℕ, g n := hg_sum.sum_le_tsum _ fun _ _ => by simp only [g]; positivity
      _ = ∫ x in (0 : ℝ)..2, (u x) ^ 2 := hg_tsum
  refine ⟨hsum_f, ?_⟩
  have ht1 : Tendsto (fun N => ∑ n ∈ Finset.range (2 * N + 1), (fCoeff u n) ^ 2)
      atTop (𝓝 (∑' n : ℕ, (fCoeff u n) ^ 2)) :=
    hsum_f.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have ht2 : Tendsto (fun N => ∑ n ∈ Finset.range (2 * N + 1), g n)
      atTop (𝓝 (∫ x in (0 : ℝ)..2, (u x) ^ 2)) := by
    rw [← hg_tsum]
    exact hg_sum.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  exact tendsto_nhds_unique ht1 (ht2.congr fun N => (hodd_eq N).symm)

/-- Derivative formula for real Fourier coefficients of a 2-periodic smooth function. -/
private lemma fCoeff_deriv_zero {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hper : Function.Periodic u 2) : fCoeff (deriv u) 0 = 0 := by
  unfold fCoeff
  simp only [fBasis_zero, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_of_cd hu x)
    ((cont_deriv_of_cd hu).intervalIntegrable 0 2)]
  have h20 : u 2 = u 0 := by simpa using hper 0
  rw [h20, sub_self, zero_mul]

private lemma fCoeff_deriv_odd_even {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hper : Function.Periodic u 2) (m : ℕ) :
    fCoeff (deriv u) (2 * m + 1) = ((m + 1 : ℕ) : ℝ) * Real.pi * fCoeff u (2 * m + 2) ∧
    fCoeff (deriv u) (2 * m + 2) = - (((m + 1 : ℕ) : ℝ) * Real.pi) * fCoeff u (2 * m + 1) := by
  let a : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi
  have h20 : u 2 = u 0 := by simpa using hper 0
  have hcos2 : Real.cos (a * 2) = 1 := by
    simp only [a]
    rw [show ((m + 1 : ℕ) : ℝ) * Real.pi * 2 = 0 + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  have hsin2 : Real.sin (a * 2) = 0 := by
    simp only [a]
    rw [show ((m + 1 : ℕ) : ℝ) * Real.pi * 2 = ((2 * (m + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * (m + 1))
  constructor
  · unfold fCoeff
    simp_rw [fBasis_odd, fBasis_even]
    have hd_cos : ∀ x ∈ uIcc (0 : ℝ) 2,
        HasDerivAt (fun y => Real.cos (a * y)) (- a * Real.sin (a * x)) x := fun x _ => by
      have h : HasDerivAt (fun y => Real.cos (a * y)) (- Real.sin (a * x) * (a * 1)) x :=
        (Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)
      exact h.congr_deriv (by ring)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 2)
      (fun x _ => hasDerivAt_of_cd hu x) hd_cos
      ((cont_deriv_of_cd hu).intervalIntegrable 0 2)
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 2)
    have hcomm : ∫ x in (0 : ℝ)..2, deriv u x * Real.cos (a * x) =
        u 2 * Real.cos (a * 2) - u 0 * Real.cos (a * 0) -
        ∫ x in (0 : ℝ)..2, u x * (- a * Real.sin (a * x)) := by
      have h1 : ∀ x, u x * (- a * Real.sin (a * x)) = u x * (- a * Real.sin (a * x)) := fun _ => rfl
      linarith [hibp]
    rw [hcomm, h20, hcos2, mul_zero, Real.cos_zero, sub_self, zero_sub]
    have h2 : ∀ x, u x * (- a * Real.sin (a * x)) = (-a) * (u x * Real.sin (a * x)) := fun _ => by
      ring
    simp_rw [h2, intervalIntegral.integral_const_mul]
    ring
  · unfold fCoeff
    simp_rw [fBasis_even, fBasis_odd]
    have hd_sin : ∀ x ∈ uIcc (0 : ℝ) 2,
        HasDerivAt (fun y => Real.sin (a * y)) (a * Real.cos (a * x)) x := fun x _ => by
      have h : HasDerivAt (fun y => Real.sin (a * y)) (Real.cos (a * x) * (a * 1)) x :=
        (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)
      exact h.congr_deriv (by ring)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 2)
      (fun x _ => hasDerivAt_of_cd hu x) hd_sin
      ((cont_deriv_of_cd hu).intervalIntegrable 0 2)
      ((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 2)
    have hcomm : ∫ x in (0 : ℝ)..2, deriv u x * Real.sin (a * x) =
        u 2 * Real.sin (a * 2) - u 0 * Real.sin (a * 0) -
        ∫ x in (0 : ℝ)..2, u x * (a * Real.cos (a * x)) := by linarith [hibp]
    rw [hcomm, hsin2, mul_zero, mul_zero, Real.sin_zero, mul_zero, sub_self, zero_sub]
    have h2 : ∀ x, u x * (a * Real.cos (a * x)) = a * (u x * Real.cos (a * x)) := fun _ => by ring
    simp_rw [h2, intervalIntegral.integral_const_mul]
    ring

private lemma fCoeff_iteratedDeriv_sq {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hper : Function.Periodic u 2) :
    ∀ j : ℕ,
      (fCoeff (iteratedDeriv j u) 0) ^ 2 = (if j = 0 then (fCoeff u 0) ^ 2 else 0) ∧
      ∀ m : ℕ,
        (fCoeff (iteratedDeriv j u) (2 * m + 1)) ^ 2 +
          (fCoeff (iteratedDeriv j u) (2 * m + 2)) ^ 2 =
        ((((m + 1 : ℕ) : ℝ) * Real.pi) ^ j) ^ 2 *
          ((fCoeff u (2 * m + 1)) ^ 2 + (fCoeff u (2 * m + 2)) ^ 2) := by
  have hper_iter : ∀ j : ℕ, Function.Periodic (iteratedDeriv j u) 2 := by
    intro j
    induction j with
    | zero => simpa [iteratedDeriv_zero] using hper
    | succ j ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hcomp := (hasDerivAt_of_cd (cd_iteratedDeriv hu j) (x + 2)).comp x
        ((hasDerivAt_id x).add_const (2 : ℝ))
      have heq : (iteratedDeriv j u ∘ fun y => id y + 2) = iteratedDeriv j u := funext ih
      rw [heq] at hcomp
      simpa using hcomp.deriv.symm
  intro j
  induction j with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ j ih =>
    constructor
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, iteratedDeriv_succ]
      rw [fCoeff_deriv_zero (cd_iteratedDeriv hu j) (hper_iter j), zero_pow (by norm_num)]
    · intro m
      rw [iteratedDeriv_succ]
      have hd := fCoeff_deriv_odd_even (cd_iteratedDeriv hu j) (hper_iter j) m
      rw [hd.1, hd.2]
      have hih := ih.2 m
      calc (((m + 1 : ℕ) : ℝ) * Real.pi * fCoeff (iteratedDeriv j u) (2 * m + 2)) ^ 2 +
            (-(((m + 1 : ℕ) : ℝ) * Real.pi) * fCoeff (iteratedDeriv j u) (2 * m + 1)) ^ 2
          = (((m + 1 : ℕ) : ℝ) * Real.pi) ^ 2 *
              ((fCoeff (iteratedDeriv j u) (2 * m + 1)) ^ 2 +
               (fCoeff (iteratedDeriv j u) (2 * m + 2)) ^ 2) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * Real.pi) ^ 2 *
              (((((m + 1 : ℕ) : ℝ) * Real.pi) ^ j) ^ 2 *
                ((fCoeff u (2 * m + 1)) ^ 2 + (fCoeff u (2 * m + 2)) ^ 2)) := by rw [hih]
        _ = ((((m + 1 : ℕ) : ℝ) * Real.pi) ^ (j + 1)) ^ 2 *
              ((fCoeff u (2 * m + 1)) ^ 2 + (fCoeff u (2 * m + 2)) ^ 2) := by
            rw [pow_succ]; ring

/-- Sobolev `H^k(S^1)` norm equivalence between `SmoothPer` and `RapidSeq`. -/
private lemma fCoeff_rapid_and_equiv (k : ℕ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : SmoothPer,
      Summable (fun n : ℕ => (((n : ℝ) + 1) ^ k * fCoeff u.1 n) ^ 2) ∧
      c * normS k (fCoeff u.1) ≤ normC k u.1 ∧
      normC k u.1 ≤ C * normS k (fCoeff u.1) := by
  -- Express ∫_0^2 (u^(j))^2 = ∑' n, ((π * fFreq n)^j * fCoeff u n)^2
  have hL2_j : ∀ (u : SmoothPer) (j : ℕ),
      Summable (fun n : ℕ => ((Real.pi * (fFreq n : ℝ)) ^ j * fCoeff u.1 n) ^ 2) ∧
      ∑' n : ℕ, ((Real.pi * (fFreq n : ℝ)) ^ j * fCoeff u.1 n) ^ 2 =
        ∫ x in (0 : ℝ)..2, (iteratedDeriv j u.1 x) ^ 2 := by
    intro u j
    obtain ⟨hsum_p, htsum_p⟩ := parseval_fCoeff (cont_iteratedDeriv u.2.1 j)
    have hpair := fCoeff_iteratedDeriv_sq u.2.1 u.2.2 j
    have hodd : ∀ N : ℕ,
        ∑ n ∈ Finset.range (2 * N + 1), ((Real.pi * (fFreq n : ℝ)) ^ j * fCoeff u.1 n) ^ 2 =
          ∑ n ∈ Finset.range (2 * N + 1), (fCoeff (iteratedDeriv j u.1) n) ^ 2 := by
      intro N
      induction N with
      | zero =>
        simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, fFreq]
        rw [hpair.1]
        cases j <;> simp
      | succ N ih =>
        rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega]
        conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
        rw [ih]
        have hf1 : fFreq (2 * N + 1) = N + 1 := by simp [fFreq]; omega
        have hf2 : fFreq (2 * N + 2) = N + 1 := by simp [fFreq]; omega
        rw [hf1, hf2]
        have hp := hpair.2 N
        have hcomm : Real.pi * ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) * Real.pi := mul_comm _ _
        rw [hcomm, mul_pow ((((N + 1 : ℕ) : ℝ) * Real.pi) ^ j),
          mul_pow ((((N + 1 : ℕ) : ℝ) * Real.pi) ^ j)]
        linarith [hp]
    have hsum_w : Summable (fun n : ℕ => ((Real.pi * (fFreq n : ℝ)) ^ j * fCoeff u.1 n) ^ 2) := by
      refine summable_of_sum_range_le (c := ∫ x in (0 : ℝ)..2, (iteratedDeriv j u.1 x) ^ 2)
        (fun _ => sq_nonneg _) fun M => ?_
      calc ∑ n ∈ Finset.range M, ((Real.pi * (fFreq n : ℝ)) ^ j * fCoeff u.1 n) ^ 2
          ≤ ∑ n ∈ Finset.range (2 * M + 1), ((Real.pi * (fFreq n : ℝ)) ^ j * fCoeff u.1 n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ => sq_nonneg _
        _ = ∑ n ∈ Finset.range (2 * M + 1), (fCoeff (iteratedDeriv j u.1) n) ^ 2 := hodd M
        _ ≤ ∑' n : ℕ, (fCoeff (iteratedDeriv j u.1) n) ^ 2 :=
            hsum_p.sum_le_tsum _ fun _ _ => sq_nonneg _
        _ = ∫ x in (0 : ℝ)..2, (iteratedDeriv j u.1 x) ^ 2 := htsum_p
    refine ⟨hsum_w, ?_⟩
    have hsub_t : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have ht1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N + 1),
        ((Real.pi * (fFreq n : ℝ)) ^ j * fCoeff u.1 n) ^ 2)
        atTop (𝓝 (∑' n : ℕ, ((Real.pi * (fFreq n : ℝ)) ^ j * fCoeff u.1 n) ^ 2)) :=
      hsum_w.hasSum.tendsto_sum_nat.comp hsub_t
    have ht2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N + 1),
        (fCoeff (iteratedDeriv j u.1) n) ^ 2)
        atTop (𝓝 (∑' n : ℕ, (fCoeff (iteratedDeriv j u.1) n) ^ 2)) :=
      hsum_p.hasSum.tendsto_sum_nat.comp hsub_t
    rw [← htsum_p]
    exact tendsto_nhds_unique ht1 (ht2.congr fun N => (hodd N).symm)
  -- Compare weights: ((n+1)^k)^2 vs ∑_{j ≤ k} (π * fFreq n)^(2j)
  -- For n = 0: (n+1)^k = 1, ∑_{j ≤ k} = 1.
  -- For n ≥ 1: fFreq n ≥ (n + 1) / 2 ≥ (n + 1) / 3, so π * fFreq n ≥ (n + 1) (since π > 3)!
  -- And π * fFreq n ≤ π * (n + 1)!
  let c0 : ℝ := 1 / (4 : ℝ) ^ k
  let C0 : ℝ := ((k : ℝ) + 1) * (Real.pi ^ k) ^ 2
  have hc0_pos : 0 < c0 := by positivity
  have hC0_pos : 0 < C0 := by positivity
  refine ⟨c0, hc0_pos, C0, hC0_pos, fun u => ?_⟩
  have hsum_0 := (hL2_j u 0).1
  have hsum_k := (hL2_j u k).1
  have hw_lower : ∀ n : ℕ,
      c0 * (((n : ℝ) + 1) ^ k * fCoeff u.1 n) ^ 2 ≤
        ((Real.pi * (fFreq n : ℝ)) ^ 0 * fCoeff u.1 n) ^ 2 +
        ((Real.pi * (fFreq n : ℝ)) ^ k * fCoeff u.1 n) ^ 2 := by
    intro n
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_pow, one_mul, fFreq, pow_zero]
      have h1 : c0 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤
        4)) (by positivity)
      have hsq : 0 ≤ (fCoeff u.1 0) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ ((Real.pi * ((0 + 1) / 2 : ℕ)) ^ k * fCoeff u.1 0) ^ 2 := sq_nonneg _
      nlinarith
    | succ n =>
      have hf_ge : (((n + 1 : ℕ) : ℝ) + 1) / 2 ≤ Real.pi * (fFreq (n + 1) : ℝ) := by
        have hfn : (n + 1 : ℕ) ≤ 2 * fFreq (n + 1) := by simp [fFreq]; omega
        have hfnR : ((n + 1 : ℕ) : ℝ) ≤ 2 * (fFreq (n + 1) : ℝ) := by exact_mod_cast hfn
        have hfn1 : (1 : ℝ) ≤ (fFreq (n + 1) : ℝ) := by
          have : 1 ≤ fFreq (n + 1) := by simp [fFreq]; omega
          exact_mod_cast this
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith
      have hpow : ((((n + 1 : ℕ) : ℝ) + 1) / 2) ^ k ≤ (Real.pi * (fFreq (n + 1) : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) hf_ge k
      have hsq_pow : c0 * (((((n + 1 : ℕ) : ℝ) + 1) ^ k) ^ 2) ≤
          ((Real.pi * (fFreq (n + 1) : ℝ)) ^ k) ^ 2 := by
        have h2 : (((((n + 1 : ℕ) : ℝ) + 1) / 2) ^ k) ^ 2 =
            c0 * ((((n + 1 : ℕ) : ℝ) + 1) ^ k) ^ 2 := by
          simp only [c0, div_pow]
          have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
            rw [← pow_mul, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm]
          rw [h4]; ring
        rw [← h2]
        exact pow_le_pow_left₀ (by positivity) hpow 2
      have hnn0 : 0 ≤ ((Real.pi * (fFreq (n + 1) : ℝ)) ^ 0 * fCoeff u.1 (n + 1)) ^ 2 := sq_nonneg _
      have hL : c0 * ((((n + 1 : ℕ) : ℝ) + 1) ^ k * fCoeff u.1 (n + 1)) ^ 2 =
          (c0 * ((((n + 1 : ℕ) : ℝ) + 1) ^ k) ^ 2) * (fCoeff u.1 (n + 1)) ^ 2 := by
        rw [mul_pow]; ring
      have hR : ((Real.pi * (fFreq (n + 1) : ℝ)) ^ k * fCoeff u.1 (n + 1)) ^ 2 =
          ((Real.pi * (fFreq (n + 1) : ℝ)) ^ k) ^ 2 * (fCoeff u.1 (n + 1)) ^ 2 :=
        mul_pow _ _ 2
      rw [hL, hR]
      have hmul := mul_le_mul_of_nonneg_right hsq_pow (sq_nonneg (fCoeff u.1 (n + 1)))
      linarith
  have hsum_S : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ k * fCoeff u.1 n) ^ 2) := by
    have hsum_c0 : Summable (fun n : ℕ => c0 * (((n : ℝ) + 1) ^ k * fCoeff u.1 n) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg hc0_pos.le (sq_nonneg _)) hw_lower
        (hsum_0.add hsum_k)
    simpa [inv_mul_cancel_left₀ hc0_pos.ne'] using hsum_c0.mul_left c0⁻¹
  refine ⟨hsum_S, ?_, ?_⟩
  · -- Lower bound: c0 * normS k ≤ normC k
    have hle_sum : c0 * normS k (fCoeff u.1) ≤
        (∫ x in (0 : ℝ)..2, (iteratedDeriv 0 u.1 x) ^ 2) +
        (∫ x in (0 : ℝ)..2, (iteratedDeriv k u.1 x) ^ 2) := by
      rw [normS, ← tsum_mul_left, ← (hL2_j u 0).2, ← (hL2_j u k).2, ← hsum_0.tsum_add hsum_k]
      exact (hsum_S.mul_left c0).tsum_le_tsum hw_lower (hsum_0.add hsum_k)
    -- Wait: if k = 0, normC 0 has only ONE term ∫ u^2, while hle_sum has TWO copies!
    -- Handle k = 0 cleanly vs k ≥ 1!
    cases k with
    | zero =>
      simp only [c0, pow_zero, div_one, one_mul, normS, normC, Fin.sum_univ_succ, Fin.sum_univ_zero,
        add_zero, Fin.val_zero, iteratedDeriv_zero, one_mul]
      exact le_of_eq (parseval_fCoeff u.2.1.continuous).2
    | succ k' =>
      have hne0k : (0 : Fin (k' + 2)) ≠ ⟨k' + 1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; simp at this
      have h2le : (∫ x in (0 : ℝ)..2, (iteratedDeriv 0 u.1 x) ^ 2) +
          (∫ x in (0 : ℝ)..2, (iteratedDeriv (k' + 1) u.1 x) ^ 2) ≤ normC (k' + 1) u.1 := by
        unfold normC
        have hsub : ({(0 : Fin (k' + 2)),
          ⟨k' + 1, by omega⟩} : Finset (Fin (k' + 2))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun r : Fin (k' + 2) => ∫ x in (0 : ℝ)..2, (iteratedDeriv r.val u.1 x) ^ 2)
          hsub fun _ _ _ =>
            intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        rw [Finset.sum_pair hne0k] at hle
        exact hle
      exact hle_sum.trans h2le
  · -- Upper bound: normC k ≤ C0 * normS k
    unfold normC
    have hj_le : ∀ r : Fin (k + 1),
        ∫ x in (0 : ℝ)..2, (iteratedDeriv r.val u.1 x) ^ 2 ≤
          (Real.pi ^ k) ^ 2 * normS k (fCoeff u.1) := by
      intro r
      rw [← (hL2_j u r.val).2, normS, ← tsum_mul_left]
      refine (hL2_j u r.val).1.tsum_le_tsum (fun n => ?_) (hsum_S.mul_left _)
      have hfreq : (fFreq n : ℝ) ≤ (n : ℝ) + 1 := by
        have : fFreq n ≤ n + 1 := by simp [fFreq]; omega
        exact_mod_cast this
      have h1 : Real.pi * (fFreq n : ℝ) ≤ Real.pi * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hfreq Real.pi_pos.le
      have hpi1 : (1 : ℝ) ≤ Real.pi * ((n : ℝ) + 1) := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have hpow : (Real.pi * (fFreq n : ℝ)) ^ r.val ≤ (Real.pi * ((n : ℝ) + 1)) ^ k :=
        (pow_le_pow_left₀ (by positivity) h1 r.val).trans
          (pow_le_pow_right₀ hpi1 (Nat.lt_succ_iff.mp r.isLt))
      have hsq : ((Real.pi * (fFreq n : ℝ)) ^ r.val) ^ 2 ≤
          (Real.pi ^ k) ^ 2 * (((n : ℝ) + 1) ^ k) ^ 2 := by
        rw [← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hpow 2
      have hA : ((Real.pi * (fFreq n : ℝ)) ^ r.val * fCoeff u.1 n) ^ 2 =
          ((Real.pi * (fFreq n : ℝ)) ^ r.val) ^ 2 * (fCoeff u.1 n) ^ 2 := mul_pow _ _ 2
      have hB : (Real.pi ^ k) ^ 2 * (((n : ℝ) + 1) ^ k * fCoeff u.1 n) ^ 2 =
          ((Real.pi ^ k) ^ 2 * (((n : ℝ) + 1) ^ k) ^ 2) * (fCoeff u.1 n) ^ 2 := by
        rw [mul_pow]; ring
      rw [hA, hB]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc ∑ r : Fin (k + 1), ∫ x in (0 : ℝ)..2, (iteratedDeriv r.val u.1 x) ^ 2
        ≤ ∑ _r : Fin (k + 1), (Real.pi ^ k) ^ 2 * normS k (fCoeff u.1) :=
          Finset.sum_le_sum fun r _ => hj_le r
      _ = C0 * normS k (fCoeff u.1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C0,
            Nat.cast_add, Nat.cast_one]
          ring

private lemma summable_rapid_mul_pow (s : RapidSeq) (r : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ r * |s.1 n|) := by
  have hs := s.2 (r + 1)
  have hinv : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num : 1 < 2)
    have hshift := (summable_nat_add_iff 1).mpr h
    refine hshift.congr fun n => ?_
    simp [Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (abs_nonneg _)) (fun n => ?_)
    ((hs.add hinv).mul_left (1 / 2))
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsplit : ((n : ℝ) + 1) ^ r * |s.1 n| =
      (((n : ℝ) + 1) ^ (r + 1) * |s.1 n|) * (1 / ((n : ℝ) + 1)) := by
    rw [pow_succ]; field_simp [hpos.ne']
  rw [hsplit]
  have hsq : 0 ≤ (((n : ℝ) + 1) ^ (r + 1) * |s.1 n|) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 -
      2 * ((((n : ℝ) + 1) ^ (r + 1) * |s.1 n|) * (1 / ((n : ℝ) + 1))) := by
    nlinarith [sq_nonneg (((n : ℝ) + 1) ^ (r + 1) * |s.1 n| - 1 / ((n : ℝ) + 1))]
  have h1 : (((n : ℝ) + 1) ^ (r + 1) * |s.1 n|) ^ 2 = (((n : ℝ) + 1) ^ (r + 1) * s.1 n) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  have h2 : (1 / ((n : ℝ) + 1)) ^ 2 = 1 / ((n : ℝ) + 1) ^ 2 := by rw [div_pow, one_pow]
  linarith

private noncomputable def fSynthPer (s : RapidSeq) : SmoothPer := by
  refine ⟨fSynth s.1, ?_, ?_⟩
  · have hterm : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x => s.1 n * fBasis n x) :=
      fun n => contDiff_const.mul (contDiff_fBasis n)
    let M : ℕ → ℕ → ℝ := fun r n => Real.pi ^ r * (((n : ℝ) + 1) ^ r * |s.1 n|)
    refine (contDiff_tsum_real (fun n x => s.1 n * fBasis n x) hterm M
      (fun r => (summable_rapid_mul_pow s r).mul_left (Real.pi ^ r)) ?_).1
    intro r n x
    have hsm : (fun y => s.1 n * fBasis n y) = s.1 n • fBasis n := rfl
    rw [hsm, iteratedDeriv_const_smul ((contDiff_fBasis n).contDiffAt.of_le (nat_le_top_withTop _)),
      smul_eq_mul, abs_mul]
    calc |s.1 n| * |iteratedDeriv r (fBasis n) x|
        ≤ |s.1 n| * (Real.pi * ((n : ℝ) + 1)) ^ r :=
          mul_le_mul_of_nonneg_left (abs_iteratedDeriv_fBasis_le n r x) (abs_nonneg _)
      _ = M r n := by simp only [M, mul_pow]; ring
  · intro x
    simp only [fSynth]
    congr 1; ext n; rw [periodic_fBasis n x]

private lemma fCoeff_fSynth (s : RapidSeq) (m : ℕ) : fCoeff (fSynth s.1) m = s.1 m := by
  have hs0 : Summable (fun n : ℕ => |s.1 n|) := by
    simpa using summable_rapid_mul_pow s 0
  have hfb_le : ∀ n x, |fBasis n x| ≤ 1 := fun n x => by
    simpa [iteratedDeriv_zero, pow_zero] using abs_iteratedDeriv_fBasis_le n 0 x
  unfold fCoeff
  have ht : Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..2,
      (∑ n ∈ Finset.range N, s.1 n * fBasis n x) * fBasis m x)
      atTop (𝓝 (∫ x in (0 : ℝ)..2, fSynth s.1 x * fBasis m x)) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    refine tendsto_integral_of_dominated_convergence (fun _ => ∑' n, |s.1 n|) ?_
      (integrableOn_const (by simp)) ?_ ?_
    · intro N
      exact ((continuous_finsetSum _ fun n _ =>
        continuous_const.mul (contDiff_fBasis n).continuous).mul
        (contDiff_fBasis m).continuous).aestronglyMeasurable
    · intro N
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      calc |∑ n ∈ Finset.range N, s.1 n * fBasis n x| * |fBasis m x|
          ≤ (∑ n ∈ Finset.range N, |s.1 n * fBasis n x|) * 1 :=
            mul_le_mul (Finset.abs_sum_le_sum_abs _ _) (hfb_le m x) (abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ ≤ ∑ n ∈ Finset.range N, |s.1 n| := by
            rw [mul_one]
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hfb_le n x)
        _ ≤ ∑' n, |s.1 n| := hs0.sum_le_tsum _ fun _ _ => abs_nonneg _
    · filter_upwards with x
      have hsum_x : Summable (fun n => s.1 n * fBasis n x) :=
        Summable.of_norm_bounded hs0 fun n => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hfb_le n x)
      exact (hsum_x.hasSum.tendsto_sum_nat).mul_const (fBasis m x)
  have hconst : ∀ᶠ N in atTop,
      ∫ x in (0 : ℝ)..2, (∑ n ∈ Finset.range N, s.1 n * fBasis n x) * fBasis m x = s.1 m := by
    filter_upwards [Filter.eventually_ge_atTop (m + 1)] with N hN
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum (f := fun n x => s.1 n * fBasis n x * fBasis m x)
      fun n _ => (((continuous_const.mul (contDiff_fBasis n).continuous).mul
        (contDiff_fBasis m).continuous).intervalIntegrable 0 2)]
    have hterm : ∀ n, ∫ x in (0 : ℝ)..2, s.1 n * fBasis n x * fBasis m x =
        if n = m then s.1 m else 0 := by
      intro n
      have hmul : ∀ x, s.1 n * fBasis n x * fBasis m x = s.1 n * (fBasis n x * fBasis m x) :=
        fun _ => by ring
      simp_rw [hmul, intervalIntegral.integral_const_mul]
      change s.1 n * fCoeff (fBasis n) m = _
      rw [fCoeff_fBasis n m]
      split_ifs with h <;> simp [h]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' (Finset.range N) m (fun _ => s.1 m)]
    simp [Finset.mem_range.mpr (by omega : m < N)]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm))

private noncomputable def fCoeffRapid (u : SmoothPer) : RapidSeq :=
  ⟨fCoeff u.1, fun k => by
    obtain ⟨_, _, _, _, h⟩ := fCoeff_rapid_and_equiv k
    exact (h u).1⟩

private lemma fSynth_fCoeff (u : SmoothPer) (x : ℝ) :
    fSynth (fCoeff u.1) x = u.1 x := by
  let v := fSynthPer (fCoeffRapid u)
  let w : ℝ → ℝ := fun y => v.1 y - u.1 y
  have hw_cont : Continuous w := v.2.1.continuous.sub u.2.1.continuous
  have hw_per : Function.Periodic w 2 := fun y => by
    simp only [w, v.2.2 y, u.2.2 y]
  have hw_coeff : ∀ m : ℕ, fCoeff w m = 0 := by
    intro m
    unfold fCoeff
    have hsub : ∀ y, w y * fBasis m y = v.1 y * fBasis m y - u.1 y * fBasis m y := fun _ => by
      simp only [w]; ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub
      (f := fun y => v.1 y * fBasis m y) (g := fun y => u.1 y * fBasis m y)
      ((v.2.1.continuous.mul (contDiff_fBasis m).continuous).intervalIntegrable 0 2)
      ((u.2.1.continuous.mul (contDiff_fBasis m).continuous).intervalIntegrable 0 2)]
    have hfs := fCoeff_fSynth (fCoeffRapid u) m
    change fCoeff (fSynth (fCoeff u.1)) m = fCoeff u.1 m at hfs
    change fCoeff (fSynth (fCoeff u.1)) m - fCoeff u.1 m = 0
    rw [hfs, sub_self]
  have hw_int : ∫ y in (0 : ℝ)..2, (w y) ^ 2 = 0 := by
    rw [← (parseval_fCoeff hw_cont).2]
    simp [hw_coeff]
  have hw_zero_Icc : ∀ y ∈ Icc (0 : ℝ) 2, w y = 0 := by
    intro y hy
    by_contra hne
    have hpos : 0 < (w y) ^ 2 := sq_pos_of_ne_zero hne
    have hopen : ∀ᶠ z in 𝓝 y, 0 < (w z) ^ 2 :=
      ((hw_cont.pow 2).continuousAt).eventually (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hopen
    let a : ℝ := max 0 (y - δ / 2)
    let b : ℝ := min 2 (y + δ / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨by norm_num, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith⟩⟩
    have h0' : ∫ z in Icc (0 : ℝ) 2, (w z) ^ 2 = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact hw_int
    have heq0 := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ => sq_nonneg _)
      ((hw_cont.pow 2).integrableOn_Icc)).mp h0'
    have hsub : Ioo a b ⊆ Icc (0 : ℝ) 2 := fun z hz =>
      ⟨(le_max_left 0 _).trans hz.1.le, hz.2.le.trans (min_le_left 2 _)⟩
    have hae_ab : ∀ᵐ z ∂(volume.restrict (Ioo a b)), (w z) ^ 2 = 0 :=
      ae_mono (Measure.restrict_mono hsub le_rfl) heq0
    have hae_pos : ∀ᵐ z ∂(volume.restrict (Ioo a b)), 0 < (w z) ^ 2 :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => hδ (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right 0 _).trans_lt hz.1],
               by linarith [hz.2.trans_le (min_le_right 2 _)]⟩)
    have hfalse : ∀ᵐ _z ∂(volume.restrict (Ioo a b)), False := by
      filter_upwards [hae_ab, hae_pos] with _ h1 h2; linarith
    rw [ae_iff] at hfalse
    simp at hfalse
    exact hab.not_ge hfalse
  -- Reduce arbitrary x to [0, 2] by 2-periodicity
  let k : ℤ := ⌊x / 2⌋
  have hx_shift : x - 2 * (k : ℝ) ∈ Icc (0 : ℝ) 2 := by
    have h1 := Int.floor_le (x / 2)
    have h2 := Int.lt_floor_add_one (x / 2)
    exact ⟨by linarith, by linarith⟩
  have hper_z : w x = w (x - 2 * (k : ℝ)) := by
    have h := hw_per.int_mul k (x - 2 * (k : ℝ))
    have heq : x - 2 * (k : ℝ) + (k : ℝ) * 2 = x := by ring
    rw [heq] at h
    exact h
  have hwx : w x = 0 := hper_z.trans (hw_zero_Icc _ hx_shift)
  exact sub_eq_zero.mp hwx

/-! ### Section 6: Pełczyński / Dyadic Simultaneous Isomorphism `SmoothIcc ≃ RapidSeq` -/

/-! #### Linearity helpers for `fCoeff`, `fSynth`, and `normA` / `normC` -/

private lemma fCoeff_add {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (n : ℕ) :
    fCoeff (fun x => u x + v x) n = fCoeff u n + fCoeff v n := by
  unfold fCoeff
  have h : ∀ x, (u x + v x) * fBasis n x = u x * fBasis n x + v x * fBasis n x := fun _ => by ring
  simp_rw [h]
  exact intervalIntegral.integral_add
    (f := fun x => u x * fBasis n x) (g := fun x => v x * fBasis n x)
    ((hu.mul (contDiff_fBasis n).continuous).intervalIntegrable 0 2)
    ((hv.mul (contDiff_fBasis n).continuous).intervalIntegrable 0 2)

private lemma fCoeff_smul (c : ℝ) (u : ℝ → ℝ) (n : ℕ) :
    fCoeff (fun x => c * u x) n = c * fCoeff u n := by
  unfold fCoeff
  have h : ∀ x, c * u x * fBasis n x = c * (u x * fBasis n x) := fun _ => by ring
  simp_rw [h]
  exact intervalIntegral.integral_const_mul c _

private lemma fSynth_add (s t : RapidSeq) (x : ℝ) :
    fSynth (fun n => s.1 n + t.1 n) x = fSynth s.1 x + fSynth t.1 x := by
  unfold fSynth
  have hfb_le : ∀ n, |fBasis n x| ≤ 1 := fun n => by
    simpa [iteratedDeriv_zero, pow_zero] using abs_iteratedDeriv_fBasis_le n 0 x
  have hs : Summable (fun n => s.1 n * fBasis n x) :=
    Summable.of_norm_bounded (by simpa using summable_rapid_mul_pow s 0) fun n => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hfb_le n)
  have ht : Summable (fun n => t.1 n * fBasis n x) :=
    Summable.of_norm_bounded (by simpa using summable_rapid_mul_pow t 0) fun n => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hfb_le n)
  rw [← hs.tsum_add ht]
  congr 1; ext n; ring

private lemma fSynth_smul (c : ℝ) (s : ℕ → ℝ) (x : ℝ) :
    fSynth (fun n => c * s n) x = c * fSynth s x := by
  unfold fSynth
  rw [← tsum_mul_left]
  congr 1; ext n; ring

private lemma normA_add_le (k : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    normA k (fun x => f x + g x) ≤ 2 * normA k f + 2 * normA k g := by
  unfold normA
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
      (iteratedDeriv r.val (fun y => f y + g y) x) ^ 2 ≤
        2 * (iteratedDeriv r.val f x) ^ 2 + 2 * (iteratedDeriv r.val g x) ^ 2 := by
    intro x _
    have hadd : iteratedDeriv r.val (fun y => f y + g y) x =
        iteratedDeriv r.val f x + iteratedDeriv r.val g x :=
      iteratedDeriv_add (hf.contDiffAt.of_le (nat_le_top_withTop _))
        (hg.contDiffAt.of_le (nat_le_top_withTop _))
    rw [hadd]
    nlinarith [sq_nonneg (iteratedDeriv r.val f x - iteratedDeriv r.val g x)]
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (((cont_iteratedDeriv (hf.add hg) r.val).pow 2).intervalIntegrable 0 1)
    (((continuous_const.mul ((cont_iteratedDeriv hf r.val).pow 2)).add
      (continuous_const.mul ((cont_iteratedDeriv hg r.val).pow 2))).intervalIntegrable 0 1) hpt
  change ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (fun y => f y + g y) x) ^ 2 ≤
    ∫ x in (0 : ℝ)..1, (2 * (iteratedDeriv r.val f x) ^ 2 + 2 * (iteratedDeriv r.val g x) ^ 2) at h1
  rw [intervalIntegral.integral_add
    (f := fun x => 2 * (iteratedDeriv r.val f x) ^ 2)
    (g := fun x => 2 * (iteratedDeriv r.val g x) ^ 2)
    ((continuous_const.mul ((cont_iteratedDeriv hf r.val).pow 2)).intervalIntegrable 0 1)
    ((continuous_const.mul ((cont_iteratedDeriv hg r.val).pow 2)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  exact h1

private lemma normC_add_le (k : ℕ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    normC k (fun x => u x + v x) ≤ 2 * normC k u + 2 * normC k v := by
  unfold normC
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hpt : ∀ x ∈ Icc (0 : ℝ) 2,
      (iteratedDeriv r.val (fun y => u y + v y) x) ^ 2 ≤
        2 * (iteratedDeriv r.val u x) ^ 2 + 2 * (iteratedDeriv r.val v x) ^ 2 := by
    intro x _
    have hadd : iteratedDeriv r.val (fun y => u y + v y) x =
        iteratedDeriv r.val u x + iteratedDeriv r.val v x :=
      iteratedDeriv_add (hu.contDiffAt.of_le (nat_le_top_withTop _))
        (hv.contDiffAt.of_le (nat_le_top_withTop _))
    rw [hadd]
    nlinarith [sq_nonneg (iteratedDeriv r.val u x - iteratedDeriv r.val v x)]
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 2)
    (((cont_iteratedDeriv (hu.add hv) r.val).pow 2).intervalIntegrable 0 2)
    (((continuous_const.mul ((cont_iteratedDeriv hu r.val).pow 2)).add
      (continuous_const.mul ((cont_iteratedDeriv hv r.val).pow 2))).intervalIntegrable 0 2) hpt
  change ∫ x in (0 : ℝ)..2, (iteratedDeriv r.val (fun y => u y + v y) x) ^ 2 ≤
    ∫ x in (0 : ℝ)..2, (2 * (iteratedDeriv r.val u x) ^ 2 + 2 * (iteratedDeriv r.val v x) ^ 2) at h1
  rw [intervalIntegral.integral_add
    (f := fun x => 2 * (iteratedDeriv r.val u x) ^ 2)
    (g := fun x => 2 * (iteratedDeriv r.val v x) ^ 2)
    ((continuous_const.mul ((cont_iteratedDeriv hu r.val).pow 2)).intervalIntegrable 0 2)
    ((continuous_const.mul ((cont_iteratedDeriv hv r.val).pow 2)).intervalIntegrable 0 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  exact h1

private lemma normA_congr_Icc (k : ℕ) {f g : ℝ → ℝ}
    (_hf : ContDiff ℝ (⊤ : ℕ∞) f) (_hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) : normA k f = normA k g := by
  unfold normA
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hev : f =ᶠ[𝓝 x] g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hfg y (Ioo_subset_Icc_self hy)
  rw [hev.iteratedDeriv_eq r.val]

/-- Cutting a smooth function that vanishes on `[-a, 0]` and `[1, 1 + a]` (`a > 0`) to `0`
outside `(0, 1)` produces a `SmoothZero` function! -/
private lemma contDiff_cut_Ioo {d : ℝ → ℝ} (hd : ContDiff ℝ (⊤ : ℕ∞) d) {a : ℝ} (ha : 0 < a)
    (hL : ∀ x ∈ Icc (-a) 0, d x = 0) (hR : ∀ x ∈ Icc 1 (1 + a), d x = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => if x ∈ Ioo (0 : ℝ) 1 then d x else 0) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hev : (fun y => if y ∈ Ioo (0 : ℝ) 1 then d y else 0) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      have hnot : y ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr (le_of_lt (Set.mem_Iio.mp hy)) h.1
      simp [hnot]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hev : (fun y => if y ∈ Ioo (0 : ℝ) 1 then d y else 0) =ᶠ[𝓝 x] d := by
        filter_upwards [Ioo_mem_nhds (by linarith : -a < x) (by linarith : x < 1 + a)] with y hy
        by_cases hmem : y ∈ Ioo (0 : ℝ) 1
        · simp [hmem]
        · simp only [hmem, ↓reduceIte]
          rcases le_or_gt y 0 with hy0 | hy0
          · exact (hL y ⟨(Set.mem_Ioo.mp hy).1.le, hy0⟩).symm
          · have hy1 : 1 ≤ y := by by_contra hlt; exact hmem ⟨hy0, not_le.mp hlt⟩
            exact (hR y ⟨hy1, (Set.mem_Ioo.mp hy).2.le⟩).symm
      exact hd.contDiffAt.congr_of_eventuallyEq hev
    · have hev : (fun y => if y ∈ Ioo (0 : ℝ) 1 then d y else 0) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        have hnot : y ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hy)) h.2
        simp [hnot]
      exact contDiffAt_const.congr_of_eventuallyEq hev

/-! #### 6A. Step 1: `SmoothPer ≃ SmoothIcc × SmoothZero` -/

private noncomputable def perExt (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℤ, extBoth f (x - 2 * (n : ℝ))

private noncomputable def perZero (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℤ, g (x - 1 - 2 * (n : ℝ))

private lemma perExt_eq_finset_near (f : ℝ → ℝ) (x : ℝ) :
    let n0 : ℤ := ⌊x / 2⌋
    ∀ y ∈ Ioo (x - 1 / 4) (x + 1 / 4),
      perExt f y = ∑ n ∈ Finset.Icc (n0 - 1) (n0 + 1), extBoth f (y - 2 * (n : ℝ)) := by
  intro n0 y hy
  unfold perExt
  refine tsum_eq_sum fun n hn => ?_
  apply extBoth_eq_zero_outside
  intro hmem
  apply hn
  rw [Finset.mem_Icc]
  have hf1 : (n0 : ℝ) ≤ x / 2 := Int.floor_le (x / 2)
  have hf2 : x / 2 < (n0 : ℝ) + 1 := Int.lt_floor_add_one (x / 2)
  have h1 : (n0 : ℝ) - 1 < (n : ℝ) + 1 := by linarith [hy.1, hy.2, hmem.1, hmem.2]
  have h2 : (n : ℝ) < (n0 : ℝ) + 2 := by linarith [hy.1, hy.2, hmem.1, hmem.2]
  have h1' : ((n0 - 1 : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h2' : ((n : ℤ) : ℝ) < ((n0 + 2 : ℤ) : ℝ) := by push_cast; linarith
  have hi1 : n0 - 1 < n + 1 := by exact_mod_cast h1'
  have hi2 : n < n0 + 2 := by exact_mod_cast h2'
  omega

private lemma perZero_eq_finset_near {g : ℝ → ℝ} (hg0 : ∀ x, x ∉ Ioo (0 : ℝ) 1 → g x = 0) (x : ℝ) :
    let n0 : ℤ := ⌊x / 2⌋
    ∀ y ∈ Ioo (x - 1 / 4) (x + 1 / 4),
      perZero g y = ∑ n ∈ Finset.Icc (n0 - 1) (n0 + 1), g (y - 1 - 2 * (n : ℝ)) := by
  intro n0 y hy
  unfold perZero
  refine tsum_eq_sum fun n hn => ?_
  apply hg0
  intro hmem
  apply hn
  rw [Finset.mem_Icc]
  have hf1 : (n0 : ℝ) ≤ x / 2 := Int.floor_le (x / 2)
  have hf2 : x / 2 < (n0 : ℝ) + 1 := Int.lt_floor_add_one (x / 2)
  have h1' : ((n0 - 2 : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by
    push_cast; linarith [hy.1, hy.2, hmem.1, hmem.2]
  have h2' : ((n : ℤ) : ℝ) < ((n0 + 2 : ℤ) : ℝ) := by
    push_cast; linarith [hy.1, hy.2, hmem.1, hmem.2]
  have hi1 : n0 - 2 < n := by exact_mod_cast h1'
  have hi2 : n < n0 + 2 := by exact_mod_cast h2'
  omega

private lemma contDiff_perExt {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (perExt f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let n0 : ℤ := ⌊x / 2⌋
  have hcd_sum : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => ∑ n ∈ Finset.Icc (n0 - 1) (n0 + 1), extBoth f (y - 2 * (n : ℝ))) :=
    ContDiff.sum fun n _ => (contDiff_extBoth hf).comp (contDiff_id.sub contDiff_const)
  refine hcd_sum.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : x - 1 / 4 < x) (by linarith : x < x + 1 / 4)]
    with y hy
  exact perExt_eq_finset_near f x y hy

private lemma periodic_perExt (f : ℝ → ℝ) : Function.Periodic (perExt f) 2 := by
  intro x
  unfold perExt
  have h := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => extBoth f (x + 2 - 2 * (n : ℝ)))
  rw [← h]
  congr 1; ext n; change extBoth f (x + 2 - 2 * ((n + 1 : ℤ) : ℝ)) = _; push_cast; congr 1; ring

private lemma perExt_eq_on_Icc (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    perExt f x = f x := by
  unfold perExt
  rw [tsum_eq_single (0 : ℤ)]
  · simp [extBoth_eq_on_Icc hx]
  · intro n hn
    apply extBoth_eq_zero_outside
    intro hmem
    apply hn
    have h1 : (-1 : ℝ) < (n : ℝ) := by linarith [hx.1, hx.2, hmem.1, hmem.2]
    have h2 : (n : ℝ) < 1 := by linarith [hx.1, hx.2, hmem.1, hmem.2]
    have hi1 : (-1 : ℤ) < n := by exact_mod_cast h1
    have hi2 : n < (1 : ℤ) := by exact_mod_cast h2
    omega

private lemma perExt_add {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : ℝ) : perExt (fun y => f y + g y) x = perExt f x + perExt g x := by
  have hx : x ∈ Ioo (x - 1 / 4) (x + 1 / 4) := ⟨by linarith, by linarith⟩
  rw [perExt_eq_finset_near _ x x hx, perExt_eq_finset_near f x x hx,
    perExt_eq_finset_near g x x hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => extBoth_add hf hg _

private lemma perExt_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    perExt (fun y => c * f y) x = c * perExt f x := by
  have hx : x ∈ Ioo (x - 1 / 4) (x + 1 / 4) := ⟨by linarith, by linarith⟩
  rw [perExt_eq_finset_near _ x x hx, perExt_eq_finset_near f x x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => extBoth_smul c f _

private lemma perExt_congr_Icc {f g : ℝ → ℝ} (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) (x : ℝ) :
    perExt f x = perExt g x := by
  unfold perExt; congr 1; ext n; exact extBoth_congr_Icc hfg _

private lemma perExt_sobolev_bound (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      normC k (perExt f) ≤ C * normA k f := by
  obtain ⟨C, hC_pos, hC⟩ := extBoth_sobolev_bound k
  refine ⟨C, hC_pos, fun f hf => ?_⟩
  have hEq : normC k (perExt f) =
      ∑ r : Fin (k + 1), ∫ x in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f) x) ^ 2 := by
    unfold normC
    refine Finset.sum_congr rfl fun r _ => ?_
    -- Split [0, 2] = [0, 9/8] ∪ [9/8, 15/8] ∪ [15/8, 2]; middle is 0, [15/8, 2] shifts to [-1/8, 0]
    have hcd_p := contDiff_perExt hf
    have hcd_e := contDiff_extBoth hf
    have hsplit1 : ∫ x in (0 : ℝ)..2, (iteratedDeriv r.val (perExt f) x) ^ 2 =
        (∫ x in (0 : ℝ)..(9 / 8), (iteratedDeriv r.val (perExt f) x) ^ 2) +
        (∫ x in (9 / 8 : ℝ)..(15 / 8), (iteratedDeriv r.val (perExt f) x) ^ 2) +
        (∫ x in (15 / 8 : ℝ)..2, (iteratedDeriv r.val (perExt f) x) ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (f := fun x => (iteratedDeriv r.val (perExt f) x) ^ 2)
        (((cont_iteratedDeriv hcd_p r.val).pow 2).intervalIntegrable 0 (15 / 8))
        (((cont_iteratedDeriv hcd_p r.val).pow 2).intervalIntegrable (15 / 8) 2),
        ← intervalIntegral.integral_add_adjacent_intervals
        (f := fun x => (iteratedDeriv r.val (perExt f) x) ^ 2)
        (((cont_iteratedDeriv hcd_p r.val).pow 2).intervalIntegrable 0 (9 / 8))
        (((cont_iteratedDeriv hcd_p r.val).pow 2).intervalIntegrable (9 / 8) (15 / 8))]
    have hpart1 : ∫ x in (0 : ℝ)..(9 / 8), (iteratedDeriv r.val (perExt f) x) ^ 2 =
        ∫ x in (0 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f) x) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 9 / 8),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 9 / 8),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hev : perExt f =ᶠ[𝓝 x] extBoth f := by
        filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : -1 / 8 < x)
          (by linarith [hx.2] : x < 15 / 8)] with y hy
        unfold perExt
        rw [tsum_eq_single (0 : ℤ)]
        · simp
        · intro n hn
          apply extBoth_eq_zero_outside
          intro hm; apply hn
          have h1 : (-1 : ℤ) < n := by
            have : (-1 : ℝ) < (n : ℝ) := by linarith [hy.1, hy.2, hm.1, hm.2]
            exact_mod_cast this
          have h2 : n < (1 : ℤ) := by
            have : (n : ℝ) < 1 := by linarith [hy.1, hy.2, hm.1, hm.2]
            exact_mod_cast this
          omega
      rw [hev.iteratedDeriv_eq r.val]
    have hpart2 : ∫ x in (9 / 8 : ℝ)..(15 / 8), (iteratedDeriv r.val (perExt f) x) ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (9 / 8 : ℝ) ≤ 15 / 8),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have h0 : ∫ x in Ioo (9 / 8 : ℝ) (15 / 8), (iteratedDeriv r.val (perExt f) x) ^ 2 =
          ∫ _x in Ioo (9 / 8 : ℝ) (15 / 8), (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        have hev : perExt f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          unfold perExt
          have hfn0 : (fun n : ℤ => extBoth f (y - 2 * (n : ℝ))) = fun _ => (0 : ℝ) := by
            ext n
            apply extBoth_eq_zero_outside
            intro hm
            have h1 : (0 : ℤ) < n := by
              have : (0 : ℝ) < (n : ℝ) := by linarith [hy.1, hm.2]
              exact_mod_cast this
            have h2 : n < (1 : ℤ) := by
              have : (n : ℝ) < 1 := by linarith [hy.2, hm.1]
              exact_mod_cast this
            omega
          rw [hfn0, tsum_zero]
        rw [hev.iteratedDeriv_eq r.val]; simp
      rw [h0]; simp
    have hpart3 : ∫ x in (15 / 8 : ℝ)..2, (iteratedDeriv r.val (perExt f) x) ^ 2 =
        ∫ x in (-1 / 8 : ℝ)..0, (iteratedDeriv r.val (extBoth f) x) ^ 2 := by
      have hcongr : ∫ x in (15 / 8 : ℝ)..2, (iteratedDeriv r.val (perExt f) x) ^ 2 =
          ∫ x in (15 / 8 : ℝ)..2, (iteratedDeriv r.val (extBoth f) (x - 2)) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (15 / 8 : ℝ) ≤ 2),
          intervalIntegral.integral_of_le (by norm_num : (15 / 8 : ℝ) ≤ 2),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        have hev : perExt f =ᶠ[𝓝 x] fun y => extBoth f (y - 2) := by
          filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : 9 / 8 < x)
            (by linarith [hx.2] : x < 25 / 8)] with y hy
          unfold perExt
          rw [tsum_eq_single (1 : ℤ)]
          · simp
          · intro n hn
            apply extBoth_eq_zero_outside
            intro hm; apply hn
            have h1 : (0 : ℤ) < n := by
              have : (0 : ℝ) < (n : ℝ) := by linarith [hy.1, hm.2]
              exact_mod_cast this
            have h2 : n < (2 : ℤ) := by
              have : (n : ℝ) < 2 := by linarith [hy.2, hm.1]
              exact_mod_cast this
            omega
        rw [hev.iteratedDeriv_eq r.val]
        have haff := iteratedDeriv_comp_affine 1 (-2) hcd_e r.val x
        simp only [one_mul, one_pow] at haff
        have heq_f : (fun y => extBoth f (y - 2)) = (fun y => extBoth f (y + -2)) :=
          funext fun y => by rw [sub_eq_add_neg]
        rw [heq_f, haff, ← sub_eq_add_neg]
      rw [hcongr]
      have hcv := intervalIntegral.integral_comp_sub_right
        (fun t => (iteratedDeriv r.val (extBoth f) t) ^ 2) (2 : ℝ) (a := (15 / 8 : ℝ)) (b := 2)
      norm_num at hcv
      simpa [neg_div] using hcv
    rw [hsplit1, hpart1, hpart2, hpart3, add_zero, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (f := fun x => (iteratedDeriv r.val (extBoth f) x) ^ 2)
      (((cont_iteratedDeriv hcd_e r.val).pow 2).intervalIntegrable (-1 / 8) 0)
      (((cont_iteratedDeriv hcd_e r.val).pow 2).intervalIntegrable 0 (9 / 8))
  rw [hEq]
  exact hC f hf

private lemma contDiff_perZero (g : SmoothZero) : ContDiff ℝ (⊤ : ℕ∞) (perZero g.1) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let n0 : ℤ := ⌊x / 2⌋
  have hcd_sum : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => ∑ n ∈ Finset.Icc (n0 - 1) (n0 + 1), g.1 (y - 1 - 2 * (n : ℝ))) :=
    ContDiff.sum fun n _ => g.2.1.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
  refine hcd_sum.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : x - 1 / 4 < x) (by linarith : x < x + 1 / 4)]
    with y hy
  exact perZero_eq_finset_near g.2.2 x y hy

private lemma periodic_perZero (g : ℝ → ℝ) : Function.Periodic (perZero g) 2 := by
  intro x
  unfold perZero
  have h := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => g (x + 2 - 1 - 2 * (n : ℝ)))
  rw [← h]
  congr 1; ext n; change g (x + 2 - 1 - 2 * ((n + 1 : ℤ) : ℝ)) = _; push_cast; congr 1; ring

private lemma perZero_eq_zero_Icc (g : SmoothZero) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    perZero g.1 x = 0 := by
  unfold perZero
  have hfn0 : (fun n : ℤ => g.1 (x - 1 - 2 * (n : ℝ))) = fun _ => (0 : ℝ) := by
    ext n
    refine g.2.2 _ fun hm => ?_
    have h1 : (-1 : ℤ) < n := by
      have : (-1 : ℝ) < (n : ℝ) := by linarith [hx.1, hm.2]
      exact_mod_cast this
    have h2 : n < (0 : ℤ) := by
      have : (n : ℝ) < 0 := by linarith [hx.2, hm.1]
      exact_mod_cast this
    omega
  rw [hfn0, tsum_zero]

private lemma perZero_eq_shift_Icc (g : SmoothZero) {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    perZero g.1 x = g.1 (x - 1) := by
  unfold perZero
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    refine g.2.2 _ fun hm => hn ?_
    have h1 : (-1 : ℤ) < n := by
      have : (-1 : ℝ) < (n : ℝ) := by linarith [hx.1, hm.2]
      exact_mod_cast this
    have h2 : n < (1 : ℤ) := by
      have : (n : ℝ) < 1 := by linarith [hx.2, hm.1]
      exact_mod_cast this
    omega

private lemma perZero_add (g₁ g₂ : SmoothZero) (x : ℝ) :
    perZero (fun y => g₁.1 y + g₂.1 y) x = perZero g₁.1 x + perZero g₂.1 x := by
  have hx : x ∈ Ioo (x - 1 / 4) (x + 1 / 4) := ⟨by linarith, by linarith⟩
  have h0 : ∀ y, y ∉ Ioo (0 : ℝ) 1 → g₁.1 y + g₂.1 y = 0 := fun y hy => by
    rw [g₁.2.2 y hy, g₂.2.2 y hy, add_zero]
  rw [perZero_eq_finset_near h0 x x hx, perZero_eq_finset_near g₁.2.2 x x hx,
    perZero_eq_finset_near g₂.2.2 x x hx, Finset.sum_add_distrib]

private lemma perZero_smul (c : ℝ) (g : SmoothZero) (x : ℝ) :
    perZero (fun y => c * g.1 y) x = c * perZero g.1 x := by
  have hx : x ∈ Ioo (x - 1 / 4) (x + 1 / 4) := ⟨by linarith, by linarith⟩
  have h0 : ∀ y, y ∉ Ioo (0 : ℝ) 1 → c * g.1 y = 0 := fun y hy => by rw [g.2.2 y hy, mul_zero]
  rw [perZero_eq_finset_near h0 x x hx, perZero_eq_finset_near g.2.2 x x hx, Finset.mul_sum]

private lemma normC_perZero (k : ℕ) (g : SmoothZero) : normC k (perZero g.1) = normA k g.1 := by
  unfold normC normA
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcd := contDiff_perZero g
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (f := fun x => (iteratedDeriv r.val (perZero g.1) x) ^ 2)
    (((cont_iteratedDeriv hcd r.val).pow 2).intervalIntegrable 0 1)
    (((cont_iteratedDeriv hcd r.val).pow 2).intervalIntegrable 1 2)]
  have h0 : ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (perZero g.1) x) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have : ∫ x in Ioo (0 : ℝ) 1, (iteratedDeriv r.val (perZero g.1) x) ^ 2 =
        ∫ _x in Ioo (0 : ℝ) 1, (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hev : perZero g.1 =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact perZero_eq_zero_Icc g (Ioo_subset_Icc_self hy)
      rw [hev.iteratedDeriv_eq r.val]; simp
    rw [this]; simp
  have h1 : ∫ x in (1 : ℝ)..2, (iteratedDeriv r.val (perZero g.1) x) ^ 2 =
      ∫ t in (0 : ℝ)..1, (iteratedDeriv r.val g.1 t) ^ 2 := by
    have hcongr : ∫ x in (1 : ℝ)..2, (iteratedDeriv r.val (perZero g.1) x) ^ 2 =
        ∫ x in (1 : ℝ)..2, (iteratedDeriv r.val g.1 (x - 1)) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hev : perZero g.1 =ᶠ[𝓝 x] fun y => g.1 (y - 1) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact perZero_eq_shift_Icc g (Ioo_subset_Icc_self hy)
      rw [hev.iteratedDeriv_eq r.val]
      have haff := iteratedDeriv_comp_affine 1 (-1) g.2.1 r.val x
      simp only [one_mul, one_pow] at haff
      have heq_f : (fun y => g.1 (y - 1)) = (fun y => g.1 (y + -1)) :=
        funext fun y => by rw [sub_eq_add_neg]
      rw [heq_f, haff, ← sub_eq_add_neg]
    rw [hcongr]
    have hcv := intervalIntegral.integral_comp_sub_right
      (fun t => (iteratedDeriv r.val g.1 t) ^ 2) (1 : ℝ) (a := (1 : ℝ)) (b := 2)
    norm_num at hcv
    exact hcv
  rw [h0, h1, zero_add]

private noncomputable def step1Inv (f : SmoothIcc) (g : SmoothZero) : SmoothPer :=
  ⟨fun x => perExt f.1 x + perZero g.1 x,
    (contDiff_perExt f.2).add (contDiff_perZero g),
    (periodic_perExt f.1).add (periodic_perZero g.1)⟩

private noncomputable def step1Fwd (u : SmoothPer) : SmoothIcc × SmoothZero := by
  let f : SmoothIcc := ⟨u.1, u.2.1⟩
  let d : ℝ → ℝ := fun x => u.1 (x + 1) - perExt u.1 (x + 1)
  have hd_cd : ContDiff ℝ (⊤ : ℕ∞) d :=
    (u.2.1.comp (contDiff_id.add contDiff_const)).sub
      ((contDiff_perExt u.2.1).comp (contDiff_id.add contDiff_const))
  have hd_per : Function.Periodic d 2 := by
    intro x
    simp only [d]
    have h1 : x + 2 + 1 = x + 1 + 2 := by ring
    rw [h1, u.2.2 (x + 1), periodic_perExt u.1 (x + 1)]
  have hd_zero_L : ∀ x ∈ Icc (-1 : ℝ) 0, d x = 0 := by
    intro x hx
    simp only [d]
    rw [perExt_eq_on_Icc u.1 ⟨by linarith [hx.1], by linarith [hx.2]⟩, sub_self]
  have hd_zero_R : ∀ x ∈ Icc (1 : ℝ) 2, d x = 0 := by
    intro x hx
    have hper : d x = d (x - 2) := by
      have h := hd_per (x - 2)
      rw [sub_add_cancel] at h
      exact h
    rw [hper]
    exact hd_zero_L (x - 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let g : SmoothZero := ⟨fun x => if x ∈ Ioo (0 : ℝ) 1 then d x else 0,
    contDiff_cut_Ioo hd_cd (a := 1) (by norm_num) hd_zero_L
      (by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hd_zero_R),
    fun x hx => by simp [hx]⟩
  exact (f, g)

private lemma step1Inv_step1Fwd (u : SmoothPer) (x : ℝ) :
    (step1Inv (step1Fwd u).1 (step1Fwd u).2).1 x = u.1 x := by
  -- Both sides are 2-periodic, so reduce to [0, 2]!
  have hperL : Function.Periodic (step1Inv (step1Fwd u).1 (step1Fwd u).2).1 2 :=
    (step1Inv (step1Fwd u).1 (step1Fwd u).2).2.2
  let k : ℤ := ⌊x / 2⌋
  have hx_shift : x - 2 * (k : ℝ) ∈ Icc (0 : ℝ) 2 := by
    have h1 := Int.floor_le (x / 2)
    have h2 := Int.lt_floor_add_one (x / 2)
    exact ⟨by linarith, by linarith⟩
  have hL : (step1Inv (step1Fwd u).1 (step1Fwd u).2).1 x =
      (step1Inv (step1Fwd u).1 (step1Fwd u).2).1 (x - 2 * (k : ℝ)) := by
    have h := hperL.int_mul k (x - 2 * (k : ℝ))
    rw [show x - 2 * (k : ℝ) + (k : ℝ) * 2 = x by ring] at h; exact h
  have hR : u.1 x = u.1 (x - 2 * (k : ℝ)) := by
    have h := u.2.2.int_mul k (x - 2 * (k : ℝ))
    rw [show x - 2 * (k : ℝ) + (k : ℝ) * 2 = x by ring] at h; exact h
  rw [hL, hR]
  set y : ℝ := x - 2 * (k : ℝ)
  change perExt u.1 y + perZero (step1Fwd u).2.1 y = u.1 y
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [perExt_eq_on_Icc u.1 ⟨hx_shift.1, hy1⟩, perZero_eq_zero_Icc _ ⟨hx_shift.1, hy1⟩, add_zero]
  · rcases lt_or_eq_of_le hx_shift.2 with hy2 | hy2
    · rw [perZero_eq_shift_Icc _ ⟨hy1.le, hy2.le⟩]
      have hmem : y - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      change perExt u.1 y + (if y - 1 ∈ Ioo (0 : ℝ) 1 then u.1 (y - 1 + 1) - perExt u.1 (y - 1 +
        1) else 0) = u.1 y
      simp only [hmem, ↓reduceIte, sub_add_cancel]
      ring
    · rw [hy2]
      have h1 : perExt u.1 2 = u.1 2 := by
        have h := periodic_perExt u.1 0
        rw [zero_add] at h
        rw [h, perExt_eq_on_Icc u.1 ⟨le_rfl, by norm_num⟩]
        have hu := u.2.2 0; rw [zero_add] at hu; exact hu.symm
      rw [h1, perZero_eq_shift_Icc _ ⟨by norm_num, le_rfl⟩]
      have hnot : (2 : ℝ) - 1 ∉ Ioo (0 : ℝ) 1 := by norm_num
      change u.1 2 + (if (2 : ℝ) - 1 ∈ Ioo (0 : ℝ) 1 then _ else 0) = u.1 2
      simp [hnot]

private lemma step1Fwd_step1Inv (f : SmoothIcc) (g : SmoothZero) :
    (∀ x ∈ Icc (0 : ℝ) 1, (step1Fwd (step1Inv f g)).1.1 x = f.1 x) ∧
    (∀ x : ℝ, (step1Fwd (step1Inv f g)).2.1 x = g.1 x) := by
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1, (step1Inv f g).1 x = f.1 x := by
    intro x hx
    change perExt f.1 x + perZero g.1 x = f.1 x
    rw [perExt_eq_on_Icc f.1 hx, perZero_eq_zero_Icc g hx, add_zero]
  refine ⟨h1, fun x => ?_⟩
  change (if x ∈ Ioo (0 : ℝ) 1 then (step1Inv f g).1 (x + 1) - perExt (step1Inv f g).1 (x +
    1) else 0) = g.1 x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [hx, ↓reduceIte]
    rw [perExt_congr_Icc h1 (x + 1)]
    change (perExt f.1 (x + 1) + perZero g.1 (x + 1)) - perExt f.1 (x + 1) = g.1 x
    rw [add_sub_cancel_left, perZero_eq_shift_Icc g ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      add_sub_cancel_right]
  · simp only [hx, ↓reduceIte, g.2.2 x hx]

private lemma step1Inv_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (f : SmoothIcc) (g : SmoothZero),
      normC k (step1Inv f g).1 ≤ C * (normA k f.1 + normA k g.1) := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := perExt_sobolev_bound k
  refine ⟨2 * max Ce 1, by positivity, fun f g => ?_⟩
  have h1 := normC_add_le k (contDiff_perExt f.2) (contDiff_perZero g)
  have h2 := hCe f.1 f.2
  have h3 := normC_perZero k g
  have hnnA := normA_nonneg k f.1
  have hnnG := normA_nonneg k g.1
  have hle1 : Ce * normA k f.1 ≤ max Ce 1 * normA k f.1 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hnnA
  have hle2 : normA k g.1 ≤ max Ce 1 * normA k g.1 := by
    have := mul_le_mul_of_nonneg_right (le_max_right Ce 1) hnnG; linarith
  change normC k (fun x => perExt f.1 x + perZero g.1 x) ≤ _
  linarith

private lemma step1Fwd_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ u : SmoothPer,
      normA k (step1Fwd u).1.1 + normA k (step1Fwd u).2.1 ≤ C * normC k u.1 := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := perExt_sobolev_bound k
  refine ⟨1 + 2 * (1 + Ce), by positivity, fun u => ?_⟩
  have hA1 : normA k (step1Fwd u).1.1 ≤ normC k u.1 := by
    unfold normA normC
    refine Finset.sum_le_sum fun r _ => ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact setIntegral_mono_set ((cont_iteratedDeriv u.2.1 r.val).pow 2).integrableOn_Ioc
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right (by norm_num)))
  have hA2 : normA k (step1Fwd u).2.1 ≤ 2 * (1 + Ce) * normC k u.1 := by
    let d : ℝ → ℝ := fun x => u.1 (x + 1) - perExt u.1 (x + 1)
    have hd_cd : ContDiff ℝ (⊤ : ℕ∞) d :=
      (u.2.1.comp (contDiff_id.add contDiff_const)).sub
        ((contDiff_perExt u.2.1).comp (contDiff_id.add contDiff_const))
    have hEq : normA k (step1Fwd u).2.1 = normA k d := by
      unfold normA
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hev : (step1Fwd u).2.1 =ᶠ[𝓝 x] d := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        change (if y ∈ Ioo (0 : ℝ) 1 then d y else 0) = d y
        simp [hy]
      rw [hev.iteratedDeriv_eq r.val]
    have hshift : normA k d ≤ normC k (fun x => u.1 x + (-1 : ℝ) * perExt u.1 x) := by
      unfold normA normC
      refine Finset.sum_le_sum fun r _ => ?_
      have hcongr : ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val d x) ^ 2 =
          ∫ x in (0 : ℝ)..1,
            (iteratedDeriv r.val (fun y => u.1 y + (-1 : ℝ) * perExt u.1 y) (x + 1)) ^ 2 := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        have hd_eq : d = fun y => (fun z => u.1 z + (-1 : ℝ) * perExt u.1 z) (1 * y + 1) := by
          ext y; simp only [d, one_mul]; ring
        rw [hd_eq, iteratedDeriv_comp_affine 1 1
          (u.2.1.add (contDiff_const.mul (contDiff_perExt u.2.1))) r.val x,
          one_pow, one_mul, one_mul]
      rw [hcongr]
      have hcv := intervalIntegral.integral_comp_add_right
        (fun t => (iteratedDeriv r.val (fun y => u.1 y + (-1 : ℝ) * perExt u.1 y) t) ^ 2)
        (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      rw [show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hcv
      rw [hcv, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact setIntegral_mono_set
        ((cont_iteratedDeriv (u.2.1.add (contDiff_const.mul
          (contDiff_perExt u.2.1))) r.val).pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_left (by norm_num)))
    have hadd := normC_add_le k u.2.1 ((contDiff_const (c := (-1 : ℝ))).mul (contDiff_perExt u.2.1))
    have hneg : normC k (fun x => (-1 : ℝ) * perExt u.1 x) = normC k (perExt u.1) := by
      unfold normC
      refine Finset.sum_congr rfl fun r _ => ?_
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hsm : (fun y => (-1 : ℝ) * perExt u.1 y) = (-1 : ℝ) • perExt u.1 := rfl
      rw [hsm, iteratedDeriv_const_smul
        ((contDiff_perExt u.2.1).contDiffAt.of_le (nat_le_top_withTop _)), smul_eq_mul, neg_one_mul,
        neg_sq]
    have hpe := hCe u.1 u.2.1
    have hA1' : normA k u.1 ≤ normC k u.1 := hA1
    have hpe2 : normC k (perExt u.1) ≤ Ce * normC k u.1 :=
      hpe.trans (mul_le_mul_of_nonneg_left hA1' hCe_pos.le)
    rw [hEq]
    linarith [hshift, hadd, hneg, hpe2]
  linarith

/-! #### 6B. Step 2: `SmoothIcc ≃ SmoothIcc × SmoothPer` -/

private noncomputable def step2InvAux (fL fR : SmoothIcc) (gM : SmoothZero) : SmoothIcc :=
  ⟨fun x => extBoth fL.1 (3 * x) + extBoth fR.1 (3 * x - 2) + gM.1 (3 * x - 1),
    ((contDiff_comp_mul 3 (contDiff_extBoth fL.2)).add
      (contDiff_comp_affine 3 (-2) (contDiff_extBoth fR.2))).add
      (contDiff_comp_affine 3 (-1) gM.2.1)⟩

private noncomputable def step2FwdAux (f : SmoothIcc) : SmoothIcc × SmoothIcc × SmoothZero := by
  let fL : SmoothIcc := ⟨fun t => f.1 (t / 3),
    contDiff_comp_mul (1 / 3) f.2 |> fun h => by
      have heq : (fun t => f.1 (t / 3)) = (fun t => f.1 ((1 / 3 : ℝ) * t)) :=
        funext fun t => congrArg f.1 (by ring)
      rwa [heq]⟩
  let fR : SmoothIcc := ⟨fun t => f.1 (2 / 3 + t / 3),
    contDiff_comp_affine (1 / 3) (2 / 3) f.2 |> fun h => by
      have heq : (fun t => f.1 (2 / 3 + t / 3)) = (fun t => f.1 ((1 / 3 : ℝ) * t + 2 / 3)) :=
        funext fun t => congrArg f.1 (by ring)
      rwa [heq]⟩
  let d : ℝ → ℝ := fun t =>
    f.1 (1 / 3 + t / 3) - extBoth fL.1 (1 + t) - extBoth fR.1 (t - 1)
  have hd_cd : ContDiff ℝ (⊤ : ℕ∞) d := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t => f.1 (1 / 3 + t / 3)) := by
      have heq : (fun t => f.1 (1 / 3 + t / 3)) = (fun t => f.1 ((1 / 3 : ℝ) * t + 1 / 3)) :=
        funext fun t => congrArg f.1 (by ring)
      rw [heq]; exact contDiff_comp_affine (1 / 3) (1 / 3) f.2
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t => extBoth fL.1 (1 + t)) := by
      have heq : (fun t => extBoth fL.1 (1 + t)) = (fun t => extBoth fL.1 (1 * t + 1)) :=
        funext fun t => by congr 1; ring
      rw [heq]; exact contDiff_comp_affine 1 1 (contDiff_extBoth fL.2)
    have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun t => extBoth fR.1 (t - 1)) := by
      have heq : (fun t => extBoth fR.1 (t - 1)) = (fun t => extBoth fR.1 (1 * t + -1)) :=
        funext fun t => by congr 1; ring
      rw [heq]; exact contDiff_comp_affine 1 (-1) (contDiff_extBoth fR.2)
    exact (h1.sub h2).sub h3
  have hd_L : ∀ t ∈ Icc (-1 : ℝ) 0, d t = 0 := by
    intro t ht
    simp only [d]
    rw [extBoth_eq_on_Icc (x := 1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      extBoth_eq_zero_outside fR.1 (x := t - 1) (fun hm => by linarith [ht.2, hm.1])]
    change f.1 (1 / 3 + t / 3) - f.1 ((1 + t) / 3) - 0 = 0
    have heq : (1 + t) / 3 = 1 / 3 + t / 3 := by ring
    rw [heq]; ring
  have hd_R : ∀ t ∈ Icc (1 : ℝ) 2, d t = 0 := by
    intro t ht
    simp only [d]
    rw [extBoth_eq_zero_outside fL.1 (x := 1 + t) (fun hm => by linarith [ht.1, hm.2]),
      extBoth_eq_on_Icc (x := t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    change f.1 (1 / 3 + t / 3) - 0 - f.1 (2 / 3 + (t - 1) / 3) = 0
    have heq : 2 / 3 + (t - 1) / 3 = 1 / 3 + t / 3 := by ring
    rw [heq]; ring
  let gM : SmoothZero := ⟨fun t => if t ∈ Ioo (0 : ℝ) 1 then d t else 0,
    contDiff_cut_Ioo hd_cd (a := 1) (by norm_num) hd_L
      (by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hd_R),
    fun t ht => by simp [ht]⟩
  exact (fL, fR, gM)

private lemma step2InvAux_step2FwdAux (f : SmoothIcc) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (step2InvAux (step2FwdAux f).1 (step2FwdAux f).2.1 (step2FwdAux f).2.2).1 x = f.1 x := by
  let p := step2FwdAux f
  change extBoth p.1.1 (3 * x) + extBoth p.2.1.1 (3 * x - 2) + p.2.2.1 (3 * x - 1) = f.1 x
  rcases le_or_gt x (1 / 3) with hx1 | hx1
  · rw [extBoth_eq_on_Icc (x := 3 * x) ⟨by linarith [hx.1], by linarith⟩,
      extBoth_eq_zero_outside _ (x := 3 * x - 2) (fun hm => by linarith [hm.1]),
      p.2.2.2.2 (3 * x - 1) (fun hm => by linarith [hm.1])]
    change f.1 (3 * x / 3) + 0 + 0 = f.1 x
    rw [show 3 * x / 3 = x by ring]; ring
  · rcases lt_or_ge x (2 / 3) with hx2 | hx2
    · have hmem : 3 * x - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      change extBoth p.1.1 (3 * x) + extBoth p.2.1.1 (3 * x - 2) +
        (if 3 * x - 1 ∈ Ioo (0 : ℝ) 1 then
          f.1 (1 / 3 + (3 * x - 1) / 3) - extBoth p.1.1 (1 + (3 * x - 1)) -
            extBoth p.2.1.1 ((3 * x - 1) - 1) else 0) = f.1 x
      simp only [hmem, ↓reduceIte]
      rw [show 1 / 3 + (3 * x - 1) / 3 = x by ring,
        show 1 + (3 * x - 1) = 3 * x by ring,
        show (3 * x - 1) - 1 = 3 * x - 2 by ring]
      ring
    · rw [extBoth_eq_zero_outside _ (x := 3 * x) (fun hm => by linarith [hm.2]),
        extBoth_eq_on_Icc (x := 3 * x - 2) ⟨by linarith, by linarith [hx.2]⟩,
        p.2.2.2.2 (3 * x - 1) (fun hm => by linarith [hm.2])]
      change 0 + f.1 (2 / 3 + (3 * x - 2) / 3) + 0 = f.1 x
      rw [show 2 / 3 + (3 * x - 2) / 3 = x by ring]; ring

private lemma step2FwdAux_step2InvAux (fL fR : SmoothIcc) (gM : SmoothZero) :
    (∀ t ∈ Icc (0 : ℝ) 1, (step2FwdAux (step2InvAux fL fR gM)).1.1 t = fL.1 t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (step2FwdAux (step2InvAux fL fR gM)).2.1.1 t = fR.1 t) ∧
    (∀ t : ℝ, (step2FwdAux (step2InvAux fL fR gM)).2.2.1 t = gM.1 t) := by
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, (step2FwdAux (step2InvAux fL fR gM)).1.1 t = fL.1 t := by
    intro t ht
    change extBoth fL.1 (3 * (t / 3)) + extBoth fR.1 (3 * (t / 3) - 2) + gM.1 (3 * (t / 3) - 1) =
      fL.1 t
    rw [show 3 * (t / 3) = t by ring,
      extBoth_eq_on_Icc ht,
      extBoth_eq_zero_outside fR.1 (fun hm => by linarith [ht.2, hm.1]),
      gM.2.2 (t - 1) (fun hm => by linarith [ht.2, hm.1])]
    ring
  have hR : ∀ t ∈ Icc (0 : ℝ) 1, (step2FwdAux (step2InvAux fL fR gM)).2.1.1 t = fR.1 t := by
    intro t ht
    change extBoth fL.1 (3 * (2 / 3 + t / 3)) + extBoth fR.1 (3 * (2 / 3 + t / 3) - 2) +
      gM.1 (3 * (2 / 3 + t / 3) - 1) = fR.1 t
    rw [show 3 * (2 / 3 + t / 3) = t + 2 by ring,
      show t + 2 - 2 = t by ring, show t + 2 - 1 = t + 1 by ring,
      extBoth_eq_zero_outside fL.1 (fun hm => by linarith [ht.1, hm.2]),
      extBoth_eq_on_Icc ht,
      gM.2.2 (t + 1) (fun hm => by linarith [ht.1, hm.2])]
    ring
  refine ⟨hL, hR, fun t => ?_⟩
  let F := step2InvAux fL fR gM
  change (if t ∈ Ioo (0 : ℝ) 1 then
    F.1 (1 / 3 + t / 3) - extBoth (step2FwdAux F).1.1 (1 + t) -
      extBoth (step2FwdAux F).2.1.1 (t - 1) else 0) = gM.1 t
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · simp only [ht, ↓reduceIte]
    rw [extBoth_congr_Icc hL (1 + t), extBoth_congr_Icc hR (t - 1)]
    change (extBoth fL.1 (3 * (1 / 3 + t / 3)) + extBoth fR.1 (3 * (1 / 3 + t / 3) - 2) +
      gM.1 (3 * (1 / 3 + t / 3) - 1)) - extBoth fL.1 (1 + t) - extBoth fR.1 (t - 1) = gM.1 t
    rw [show 3 * (1 / 3 + t / 3) = 1 + t by ring,
      show 1 + t - 2 = t - 1 by ring, show 1 + t - 1 = t by ring]
    ring
  · simp only [ht, ↓reduceIte, gM.2.2 t ht]

private noncomputable def step2Fwd (f : SmoothIcc) : SmoothIcc × SmoothPer :=
  let p := step2FwdAux f
  (p.1, step1Inv p.2.1 p.2.2)

private noncomputable def step2Inv (fL : SmoothIcc) (u : SmoothPer) : SmoothIcc :=
  let q := step1Fwd u
  step2InvAux fL q.1 q.2

private lemma step2Inv_step2Fwd (f : SmoothIcc) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (step2Inv (step2Fwd f).1 (step2Fwd f).2).1 x = f.1 x := by
  let p := step2FwdAux f
  have h1 := step1Fwd_step1Inv p.2.1 p.2.2
  have hEq : (step2Inv p.1 (step1Inv p.2.1 p.2.2)).1 x = (step2InvAux p.1 p.2.1 p.2.2).1 x := by
    change extBoth p.1.1 (3 * x) + extBoth (step1Fwd (step1Inv p.2.1 p.2.2)).1.1 (3 * x - 2) +
        (step1Fwd (step1Inv p.2.1 p.2.2)).2.1 (3 * x - 1) =
      extBoth p.1.1 (3 * x) + extBoth p.2.1.1 (3 * x - 2) + p.2.2.1 (3 * x - 1)
    rw [extBoth_congr_Icc h1.1, h1.2]
  exact hEq.trans (step2InvAux_step2FwdAux f hx)

private lemma step2Fwd_step2Inv (fL : SmoothIcc) (u : SmoothPer) :
    (∀ t ∈ Icc (0 : ℝ) 1, (step2Fwd (step2Inv fL u)).1.1 t = fL.1 t) ∧
    (∀ x : ℝ, (step2Fwd (step2Inv fL u)).2.1 x = u.1 x) := by
  let q := step1Fwd u
  have h := step2FwdAux_step2InvAux fL q.1 q.2
  refine ⟨h.1, fun x => ?_⟩
  change perExt (step2FwdAux (step2InvAux fL q.1 q.2)).2.1.1 x +
      perZero (step2FwdAux (step2InvAux fL q.1 q.2)).2.2.1 x = u.1 x
  rw [perExt_congr_Icc h.2.1 x, show (step2FwdAux (step2InvAux fL q.1 q.2)).2.2.1 = q.2.1 from
    funext h.2.2]
  exact step1Inv_step1Fwd u x

/-- Rescaling bound for `normA k (fun x => h (a * x + b))` when `a > 0`. -/
private lemma normA_comp_affine_le (k : ℕ) {a b : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    normA k (fun x => h (a * x + b)) ≤
      (max 1 a) ^ (2 * k) / a *
        ∑ r : Fin (k + 1), ∫ t in b..(a + b), (iteratedDeriv r.val h t) ^ 2 := by
  unfold normA
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hcongr : ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (fun y => h (a * y + b)) x) ^ 2 =
      (a ^ r.val) ^ 2 * ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val h (a * x + b)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [iteratedDeriv_comp_affine a b hh r.val x, mul_pow]
  have hcv : ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val h (a * x + b)) ^ 2 =
      a⁻¹ * ∫ t in b..(a + b), (iteratedDeriv r.val h t) ^ 2 := by
    have h1 := intervalIntegral.integral_comp_mul_add
      (fun t => (iteratedDeriv r.val h t) ^ 2) ha.ne' b (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at h1
    exact h1
  rw [hcongr, hcv, ← mul_assoc]
  have hpow : (a ^ r.val) ^ 2 ≤ (max 1 a) ^ (2 * k) := by
    rw [← pow_mul, mul_comm r.val 2]
    exact (pow_le_pow_left₀ ha.le (le_max_right 1 a) (2 * r.val)).trans
      (pow_le_pow_right₀ (le_max_left 1 a) (by have := r.isLt; omega))
  have hnn : 0 ≤ ∫ t in b..(a + b), (iteratedDeriv r.val h t) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hdiv : (a ^ r.val) ^ 2 * a⁻¹ ≤ (max 1 a) ^ (2 * k) / a := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr ha.le)
  exact mul_le_mul_of_nonneg_right hdiv hnn

private lemma step2Inv_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (fL : SmoothIcc) (u : SmoothPer),
      normA k (step2Inv fL u).1 ≤ C * (normA k fL.1 + normC k u.1) := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := extBoth_sobolev_bound k
  obtain ⟨C1, hC1_pos, hC1⟩ := step1Fwd_bounds k
  let M3 : ℝ := (3 : ℝ) ^ (2 * k) / 3
  refine ⟨4 * M3 * (Ce + 1) * (C1 + 1), by positivity, fun fL u => ?_⟩
  let q := step1Fwd u
  have hadd1 := normA_add_le k
    ((contDiff_comp_mul 3 (contDiff_extBoth fL.2)).add
      (contDiff_comp_affine 3 (-2) (contDiff_extBoth q.1.2)))
    (contDiff_comp_affine 3 (-1) q.2.2.1)
  have hadd2 := normA_add_le k
    (contDiff_comp_mul 3 (contDiff_extBoth fL.2))
    (contDiff_comp_affine 3 (-2) (contDiff_extBoth q.1.2))
  -- Bound each of the three rescaled terms!
  have hT1 : normA k (fun x => extBoth fL.1 (3 * x)) ≤ M3 * Ce * normA k fL.1 := by
    have h := normA_comp_affine_le k (a := 3) (b := 0) (by norm_num) (contDiff_extBoth fL.2)
    have hmax : max (1 : ℝ) 3 = 3 := max_eq_right (by norm_num)
    rw [hmax] at h
    have hsub : ∑ r : Fin (k + 1), ∫ t in (0 : ℝ)..(3 + 0),
      (iteratedDeriv r.val (extBoth fL.1) t) ^ 2 ≤
        ∑ r : Fin (k + 1), ∫ t in (-1 / 8 : ℝ)..(9 / 8),
          (iteratedDeriv r.val (extBoth fL.1) t) ^ 2 := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [show (3 : ℝ) + 0 = 3 by norm_num]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (f := fun t => (iteratedDeriv r.val (extBoth fL.1) t) ^ 2)
        (((cont_iteratedDeriv (contDiff_extBoth fL.2) r.val).pow 2).intervalIntegrable 0 (9 / 8))
        (((cont_iteratedDeriv (contDiff_extBoth fL.2) r.val).pow 2).intervalIntegrable (9 / 8) 3)]
      have hzero : ∫ t in (9 / 8 : ℝ)..3, (iteratedDeriv r.val (extBoth fL.1) t) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (9 / 8 : ℝ) ≤ 3),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have : ∫ t in Ioo (9 / 8 : ℝ) 3, (iteratedDeriv r.val (extBoth fL.1) t) ^ 2 =
            ∫ _t in Ioo (9 / 8 : ℝ) 3, (0 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hev : extBoth fL.1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
            filter_upwards [Ioi_mem_nhds ht.1] with y hy
            exact extBoth_eq_zero_outside _ fun hm => not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hy)) hm.2
          rw [hev.iteratedDeriv_eq r.val]; simp
        rw [this]; simp
      rw [hzero, add_zero, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 9 / 8),
        intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 9 / 8)]
      exact setIntegral_mono_set
        ((cont_iteratedDeriv (contDiff_extBoth fL.2) r.val).pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_left (by norm_num)))
    have hEq_fn : (fun x => extBoth fL.1 (3 * x)) = (fun x => extBoth fL.1 (3 * x + 0)) := by
      ext x; simp
    rw [hEq_fn]
    calc normA k (fun x => extBoth fL.1 (3 * x + 0))
        ≤ M3 * ∑ r : Fin (k + 1), ∫ t in (0 : ℝ)..(3 + 0),
          (iteratedDeriv r.val (extBoth fL.1) t) ^ 2 := h
      _ ≤ M3 * ∑ r : Fin (k + 1), ∫ t in (-1 / 8 : ℝ)..(9 / 8),
        (iteratedDeriv r.val (extBoth fL.1) t) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ M3 * (Ce * normA k fL.1) := mul_le_mul_of_nonneg_left (hCe fL.1 fL.2) (by positivity)
      _ = M3 * Ce * normA k fL.1 := by ring
  have hT2 : normA k (fun x => extBoth q.1.1 (3 * x + -2)) ≤ M3 * Ce * normA k q.1.1 := by
    have h := normA_comp_affine_le k (a := 3) (b := -2) (by norm_num) (contDiff_extBoth q.1.2)
    have hmax : max (1 : ℝ) 3 = 3 := max_eq_right (by norm_num)
    rw [hmax] at h
    have hsub : ∑ r : Fin (k + 1), ∫ t in (-2 : ℝ)..(3 + -2),
      (iteratedDeriv r.val (extBoth q.1.1) t) ^ 2 ≤
        ∑ r : Fin (k + 1), ∫ t in (-1 / 8 : ℝ)..(9 / 8),
          (iteratedDeriv r.val (extBoth q.1.1) t) ^ 2 := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [show (3 : ℝ) + -2 = 1 by norm_num,
        ← intervalIntegral.integral_add_adjacent_intervals
        (f := fun t => (iteratedDeriv r.val (extBoth q.1.1) t) ^ 2)
        (((cont_iteratedDeriv (contDiff_extBoth q.1.2) r.val).pow 2).intervalIntegrable (-2)
          (-1 / 8))
        (((cont_iteratedDeriv (contDiff_extBoth q.1.2) r.val).pow 2).intervalIntegrable (-1 / 8) 1)]
      have hzero : ∫ t in (-2 : ℝ)..(-1 / 8), (iteratedDeriv r.val (extBoth q.1.1) t) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ -1 / 8),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have : ∫ t in Ioo (-2 : ℝ) (-1 / 8), (iteratedDeriv r.val (extBoth q.1.1) t) ^ 2 =
            ∫ _t in Ioo (-2 : ℝ) (-1 / 8), (0 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hev : extBoth q.1.1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
            filter_upwards [Iio_mem_nhds ht.2] with y hy
            exact extBoth_eq_zero_outside _ fun hm => not_lt.mpr (le_of_lt (Set.mem_Iio.mp hy)) hm.1
          rw [hev.iteratedDeriv_eq r.val]; simp
        rw [this]; simp
      rw [hzero, zero_add, intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 9 / 8)]
      exact setIntegral_mono_set
        ((cont_iteratedDeriv (contDiff_extBoth q.1.2) r.val).pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right (by norm_num)))
    calc normA k (fun x => extBoth q.1.1 (3 * x + -2))
        ≤ M3 * ∑ r : Fin (k + 1), ∫ t in (-2 : ℝ)..(3 + -2),
          (iteratedDeriv r.val (extBoth q.1.1) t) ^ 2 := h
      _ ≤ M3 * ∑ r : Fin (k + 1), ∫ t in (-1 / 8 : ℝ)..(9 / 8),
        (iteratedDeriv r.val (extBoth q.1.1) t) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ M3 * (Ce * normA k q.1.1) := mul_le_mul_of_nonneg_left (hCe q.1.1 q.1.2) (by positivity)
      _ = M3 * Ce * normA k q.1.1 := by ring
  have hT3 : normA k (fun x => q.2.1 (3 * x + -1)) ≤ M3 * normA k q.2.1 := by
    have h := normA_comp_affine_le k (a := 3) (b := -1) (by norm_num) q.2.2.1
    have hmax : max (1 : ℝ) 3 = 3 := max_eq_right (by norm_num)
    rw [hmax] at h
    have hsub : ∑ r : Fin (k + 1), ∫ t in (-1 : ℝ)..(3 + -1), (iteratedDeriv r.val q.2.1 t) ^ 2 =
        normA k q.2.1 := by
      unfold normA
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsp1 : ∫ t in (-1 : ℝ)..2, (iteratedDeriv r.val q.2.1 t) ^ 2 =
          (∫ t in (-1 : ℝ)..0, (iteratedDeriv r.val q.2.1 t) ^ 2) +
          (∫ t in (0 : ℝ)..2, (iteratedDeriv r.val q.2.1 t) ^ 2) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (f := fun t => (iteratedDeriv r.val q.2.1 t) ^ 2)
          (((cont_iteratedDeriv q.2.2.1 r.val).pow 2).intervalIntegrable (-1) 0)
          (((cont_iteratedDeriv q.2.2.1 r.val).pow 2).intervalIntegrable 0 2)).symm
      have hsp2 : ∫ t in (0 : ℝ)..2, (iteratedDeriv r.val q.2.1 t) ^ 2 =
          (∫ t in (0 : ℝ)..1, (iteratedDeriv r.val q.2.1 t) ^ 2) +
          (∫ t in (1 : ℝ)..2, (iteratedDeriv r.val q.2.1 t) ^ 2) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (f := fun t => (iteratedDeriv r.val q.2.1 t) ^ 2)
          (((cont_iteratedDeriv q.2.2.1 r.val).pow 2).intervalIntegrable 0 1)
          (((cont_iteratedDeriv q.2.2.1 r.val).pow 2).intervalIntegrable 1 2)).symm
      rw [show (3 : ℝ) + -1 = 2 by norm_num, hsp1, hsp2]
      have hz1 : ∫ t in (-1 : ℝ)..0, (iteratedDeriv r.val q.2.1 t) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
          setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) (fun t ht => by
            rw [iteratedDeriv_eq_zero_of_notMem_Ioo q.2.2.1 q.2.2.2 r.val
              (fun hm => not_lt.mpr ht.2 hm.1)]; norm_num),
          integral_zero]
      have hz2 : ∫ t in (1 : ℝ)..2, (iteratedDeriv r.val q.2.1 t) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
          setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) (fun t ht => by
            rw [iteratedDeriv_eq_zero_of_notMem_Ioo q.2.2.1 q.2.2.2 r.val
              (fun hm => not_lt.mpr ht.1.le hm.2)]; norm_num),
          integral_zero]
      rw [hz1, hz2, zero_add, add_zero]
    rwa [hsub] at h
  have hq := hC1 u
  have hnn_fL := normA_nonneg k fL.1
  have hnn_q1 := normA_nonneg k q.1.1
  have hnn_q2 := normA_nonneg k q.2.1
  have hnn_u := normC_nonneg k u.1
  have hM3_pos : 0 < M3 := by positivity
  have hEq_goal : (step2Inv fL u).1 = fun x =>
      (extBoth fL.1 (3 * x) + extBoth q.1.1 (3 * x + -2)) + q.2.1 (3 * x + -1) :=
    funext fun x => by
      change (extBoth fL.1 (3 * x) + extBoth q.1.1 (3 * x - 2)) + q.2.1 (3 * x - 1) = _
      rw [sub_eq_add_neg, sub_eq_add_neg]
  rw [hEq_goal]
  have hcomb : normA k (fun x => (extBoth fL.1 (3 * x) + extBoth q.1.1 (3 * x + -2)) +
    q.2.1 (3 * x + -1)) ≤
      4 * M3 * Ce * normA k fL.1 + 4 * M3 * Ce * normA k q.1.1 + 2 * M3 * normA k q.2.1 := by
    linarith only [hadd1, hadd2, hT1, hT2, hT3]
  have hCe_le : Ce ≤ (Ce + 1) * (C1 + 1) := by nlinarith only [hCe_pos, hC1_pos]
  have hle1 : 4 * M3 * Ce * normA k fL.1 ≤ 4 * M3 * (Ce + 1) * (C1 + 1) * normA k fL.1 := by
    have h1 : 4 * M3 * Ce ≤ 4 * M3 * ((Ce + 1) * (C1 + 1)) :=
      mul_le_mul_of_nonneg_left hCe_le (by positivity)
    have h2 : 4 * M3 * ((Ce + 1) * (C1 + 1)) = 4 * M3 * (Ce + 1) * (C1 + 1) := by ring
    rw [h2] at h1
    exact mul_le_mul_of_nonneg_right h1 hnn_fL
  have hle2 : 4 * M3 * Ce * normA k q.1.1 + 2 * M3 * normA k q.2.1 ≤
      4 * M3 * (Ce + 1) * (C1 + 1) * normC k u.1 := by
    have ha : 4 * M3 * Ce ≤ 4 * M3 * (Ce + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [] : Ce ≤ Ce + 1) (by positivity)
    have hb : 2 * M3 ≤ 4 * M3 * (Ce + 1) := by nlinarith only [hM3_pos, hCe_pos]
    have h1 : 4 * M3 * Ce * normA k q.1.1 + 2 * M3 * normA k q.2.1 ≤
        4 * M3 * (Ce + 1) * (normA k q.1.1 + normA k q.2.1) := by
      have ha' := mul_le_mul_of_nonneg_right ha hnn_q1
      have hb' := mul_le_mul_of_nonneg_right hb hnn_q2
      linarith only [ha', hb']
    have h2 : 4 * M3 * (Ce + 1) * (normA k q.1.1 + normA k q.2.1) ≤
        4 * M3 * (Ce + 1) * (C1 * normC k u.1) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h3 : 4 * M3 * (Ce + 1) * (C1 * normC k u.1) ≤
        4 * M3 * (Ce + 1) * (C1 + 1) * normC k u.1 := by
      have hc : C1 ≤ C1 + 1 := by linarith only []
      have hc' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hnn_u)
        (by positivity : 0 ≤ 4 * M3 * (Ce + 1))
      linarith only [hc']
    linarith only [h1, h2, h3]
  linarith only [hcomb, hle1, hle2]

private lemma step2Fwd_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ f : SmoothIcc,
      normA k (step2Fwd f).1.1 + normC k (step2Fwd f).2.1 ≤ C * normA k f.1 := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := extBoth_sobolev_bound k
  obtain ⟨C1, hC1_pos, hC1⟩ := step1Inv_bounds k
  refine ⟨3 + C1 * (3 + 12 * (1 + 2 * Ce)), by positivity, fun f => ?_⟩
  let p := step2FwdAux f
  -- Bound normA k p.1 ≤ 3 * normA k f and normA k p.2.1 ≤ 3 * normA k f
  have hL : normA k p.1.1 ≤ 3 * normA k f.1 := by
    have h := normA_comp_affine_le k (a := 1 / 3) (b := 0) (by norm_num) f.2
    have hmax : max (1 : ℝ) (1 / 3) = 1 := max_eq_left (by norm_num)
    rw [hmax, one_pow] at h
    have hdiv : (1 : ℝ) / (1 / 3) = 3 := by norm_num
    rw [hdiv] at h
    have hEq_fn : p.1.1 = fun x => f.1 ((1 / 3 : ℝ) * x + 0) :=
      funext fun x => congrArg f.1 (by ring)
    rw [hEq_fn]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    unfold normA
    refine Finset.sum_le_sum fun r _ => ?_
    rw [show (1 / 3 : ℝ) + 0 = 1 / 3 by norm_num,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact setIntegral_mono_set ((cont_iteratedDeriv f.2 r.val).pow 2).integrableOn_Ioc
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right (by norm_num)))
  have hR : normA k p.2.1.1 ≤ 3 * normA k f.1 := by
    have h := normA_comp_affine_le k (a := 1 / 3) (b := 2 / 3) (by norm_num) f.2
    have hmax : max (1 : ℝ) (1 / 3) = 1 := max_eq_left (by norm_num)
    rw [hmax, one_pow, show (1 : ℝ) / (1 / 3) = 3 by norm_num] at h
    have hEq_fn : p.2.1.1 = fun x => f.1 ((1 / 3 : ℝ) * x + 2 / 3) :=
      funext fun x => congrArg f.1 (by ring)
    rw [hEq_fn]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    unfold normA
    refine Finset.sum_le_sum fun r _ => ?_
    rw [show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num,
      intervalIntegral.integral_of_le (by norm_num : (2 / 3 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact setIntegral_mono_set ((cont_iteratedDeriv f.2 r.val).pow 2).integrableOn_Ioc
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_left (by norm_num)))
  have hM : normA k p.2.2.1 ≤ 12 * (1 + 2 * Ce) * normA k f.1 := by
    let fM : ℝ → ℝ := fun t => f.1 ((1 / 3 : ℝ) * t + 1 / 3)
    let eL : ℝ → ℝ := fun t => (-1 : ℝ) * extBoth p.1.1 (1 * t + 1)
    let eR : ℝ → ℝ := fun t => (-1 : ℝ) * extBoth p.2.1.1 (1 * t + (-1))
    have hfM_cd : ContDiff ℝ (⊤ : ℕ∞) fM := contDiff_comp_affine (1 / 3) (1 / 3) f.2
    have heL_cd : ContDiff ℝ (⊤ : ℕ∞) eL :=
      contDiff_const.mul (contDiff_comp_affine 1 1 (contDiff_extBoth p.1.2))
    have heR_cd : ContDiff ℝ (⊤ : ℕ∞) eR :=
      contDiff_const.mul (contDiff_comp_affine 1 (-1) (contDiff_extBoth p.2.1.2))
    have hEq_M : normA k p.2.2.1 = normA k (fun t => (fM t + eL t) + eR t) := by
      unfold normA
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hev : p.2.2.1 =ᶠ[𝓝 t] fun y => (fM y + eL y) + eR y := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        change (if y ∈ Ioo (0 : ℝ) 1 then
          f.1 (1 / 3 + y / 3) - extBoth p.1.1 (1 + y) - extBoth p.2.1.1 (y - 1) else 0) = _
        simp only [hy, ↓reduceIte, fM, eL, eR]
        rw [show (1 / 3 : ℝ) * y + 1 / 3 = 1 / 3 + y / 3 by ring,
          show 1 * y + 1 = 1 + y by ring, show 1 * y + -1 = y - 1 by ring]
        ring
      rw [hev.iteratedDeriv_eq r.val]
    have ha1 := normA_add_le k (hfM_cd.add heL_cd) heR_cd
    have ha2 := normA_add_le k hfM_cd heL_cd
    have hfM_le : normA k fM ≤ 3 * normA k f.1 := by
      have h := normA_comp_affine_le k (a := 1 / 3) (b := 1 / 3) (by norm_num) f.2
      rw [max_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 1), one_pow,
        show (1 : ℝ) / (1 / 3) = 3 by norm_num] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      unfold normA
      refine Finset.sum_le_sum fun r _ => ?_
      rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
        intervalIntegral.integral_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact setIntegral_mono_set ((cont_iteratedDeriv f.2 r.val).pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc (by norm_num) (by norm_num)))
    have heL_le : normA k eL ≤ Ce * normA k p.1.1 := by
      have hneg : normA k eL = normA k (fun t => extBoth p.1.1 (1 * t + 1)) := by
        unfold normA
        refine Finset.sum_congr rfl fun r _ => intervalIntegral.integral_congr fun t _ => ?_
        have hsm : eL = (-1 : ℝ) • (fun y => extBoth p.1.1 (1 * y + 1)) := rfl
        rw [hsm, iteratedDeriv_const_smul
          ((contDiff_comp_affine 1 1 (contDiff_extBoth p.1.2)).contDiffAt.of_le
            (nat_le_top_withTop _)),
          smul_eq_mul, neg_one_mul, neg_sq]
      rw [hneg]
      have h := normA_comp_affine_le k (a := 1) (b := 1) (by norm_num) (contDiff_extBoth p.1.2)
      rw [max_self, one_pow, div_one, one_mul] at h
      refine h.trans ((?_ : _ ≤ _).trans (hCe p.1.1 p.1.2))
      refine Finset.sum_le_sum fun r _ => ?_
      rw [show (1 : ℝ) + 1 = 2 by norm_num,
        ← intervalIntegral.integral_add_adjacent_intervals
        (f := fun t => (iteratedDeriv r.val (extBoth p.1.1) t) ^ 2)
        (((cont_iteratedDeriv (contDiff_extBoth p.1.2) r.val).pow 2).intervalIntegrable 1 (9 / 8))
        (((cont_iteratedDeriv (contDiff_extBoth p.1.2) r.val).pow 2).intervalIntegrable (9 / 8) 2)]
      have hz : ∫ t in (9 / 8 : ℝ)..2, (iteratedDeriv r.val (extBoth p.1.1) t) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (9 / 8 : ℝ) ≤ 2),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have : ∫ t in Ioo (9 / 8 : ℝ) 2, (iteratedDeriv r.val (extBoth p.1.1) t) ^ 2 =
            ∫ _t in Ioo (9 / 8 : ℝ) 2, (0 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hev : extBoth p.1.1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
            filter_upwards [Ioi_mem_nhds ht.1] with y hy
            exact extBoth_eq_zero_outside _ fun hm => not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hy)) hm.2
          rw [hev.iteratedDeriv_eq r.val]; simp
        rw [this]; simp
      rw [hz, add_zero, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 9 / 8),
        intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 9 / 8)]
      exact setIntegral_mono_set
        ((cont_iteratedDeriv (contDiff_extBoth p.1.2) r.val).pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_left (by norm_num)))
    have heR_le : normA k eR ≤ Ce * normA k p.2.1.1 := by
      have hneg : normA k eR = normA k (fun t => extBoth p.2.1.1 (1 * t + (-1))) := by
        unfold normA
        refine Finset.sum_congr rfl fun r _ => intervalIntegral.integral_congr fun t _ => ?_
        have hsm : eR = (-1 : ℝ) • (fun y => extBoth p.2.1.1 (1 * y + (-1))) := rfl
        rw [hsm, iteratedDeriv_const_smul
          ((contDiff_comp_affine 1 (-1) (contDiff_extBoth p.2.1.2)).contDiffAt.of_le
            (nat_le_top_withTop _)),
          smul_eq_mul, neg_one_mul, neg_sq]
      rw [hneg]
      have h := normA_comp_affine_le k (a := 1) (b := -1) (by norm_num) (contDiff_extBoth p.2.1.2)
      rw [max_self, one_pow, div_one, one_mul] at h
      refine h.trans ((?_ : _ ≤ _).trans (hCe p.2.1.1 p.2.1.2))
      refine Finset.sum_le_sum fun r _ => ?_
      rw [show (1 : ℝ) + -1 = 0 by norm_num,
        ← intervalIntegral.integral_add_adjacent_intervals
        (f := fun t => (iteratedDeriv r.val (extBoth p.2.1.1) t) ^ 2)
        (((cont_iteratedDeriv (contDiff_extBoth p.2.1.2) r.val).pow 2).intervalIntegrable (-1)
          (-1 / 8))
        (((cont_iteratedDeriv (contDiff_extBoth p.2.1.2) r.val).pow 2).intervalIntegrable
          (-1 / 8) 0)]
      have hz : ∫ t in (-1 : ℝ)..(-1 / 8), (iteratedDeriv r.val (extBoth p.2.1.1) t) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 8),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have : ∫ t in Ioo (-1 : ℝ) (-1 / 8), (iteratedDeriv r.val (extBoth p.2.1.1) t) ^ 2 =
            ∫ _t in Ioo (-1 : ℝ) (-1 / 8), (0 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hev : extBoth p.2.1.1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
            filter_upwards [Iio_mem_nhds ht.2] with y hy
            exact extBoth_eq_zero_outside _ fun hm => not_lt.mpr (le_of_lt (Set.mem_Iio.mp hy)) hm.1
          rw [hev.iteratedDeriv_eq r.val]; simp
        rw [this]; simp
      rw [hz, zero_add, intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 0),
        intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 9 / 8)]
      exact setIntegral_mono_set
        ((cont_iteratedDeriv (contDiff_extBoth p.2.1.2) r.val).pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right (by norm_num)))
    rw [hEq_M]
    have hCe_nn : 0 ≤ Ce := hCe_pos.le
    nlinarith [ha1, ha2, hfM_le, heL_le, heR_le, hL, hR, normA_nonneg k f.1]
  have h1 := hC1 p.2.1 p.2.2
  have h2 : C1 * (normA k p.2.1.1 + normA k p.2.2.1) ≤
      C1 * (3 + 12 * (1 + 2 * Ce)) * normA k f.1 := by
    have : normA k p.2.1.1 + normA k p.2.2.1 ≤ (3 + 12 * (1 + 2 * Ce)) * normA k f.1 := by
      linarith [hR, hM]
    have := mul_le_mul_of_nonneg_left this hC1_pos.le
    linarith
  change normA k p.1.1 + normC k (step1Inv p.2.1 p.2.2).1 ≤ _
  linarith [hL, h1, h2]

/-! #### Linearity of Step 1 and Step 2 -/

private lemma step1Inv_add (f₁ f₂ : SmoothIcc) (g₁ g₂ : SmoothZero) (x : ℝ) :
    (step1Inv ⟨fun y => f₁.1 y + f₂.1 y, f₁.2.add f₂.2⟩
      ⟨fun y => g₁.1 y + g₂.1 y, g₁.2.1.add g₂.2.1,
        fun y hy => by dsimp only; rw [g₁.2.2 y hy, g₂.2.2 y hy, add_zero]⟩).1 x =
      (step1Inv f₁ g₁).1 x + (step1Inv f₂ g₂).1 x := by
  change perExt (fun y => f₁.1 y + f₂.1 y) x + perZero (fun y => g₁.1 y + g₂.1 y) x =
    (perExt f₁.1 x + perZero g₁.1 x) + (perExt f₂.1 x + perZero g₂.1 x)
  rw [perExt_add f₁.2 f₂.2, perZero_add g₁ g₂]; ring

private lemma step1Inv_smul (c : ℝ) (f : SmoothIcc) (g : SmoothZero) (x : ℝ) :
    (step1Inv ⟨fun y => c * f.1 y, contDiff_const.mul f.2⟩
      ⟨fun y => c * g.1 y, contDiff_const.mul g.2.1,
        fun y hy => by dsimp only; rw [g.2.2 y hy, mul_zero]⟩).1 x =
      c * (step1Inv f g).1 x := by
  change perExt (fun y => c * f.1 y) x + perZero (fun y => c * g.1 y) x =
    c * (perExt f.1 x + perZero g.1 x)
  rw [perExt_smul, perZero_smul]; ring

private lemma step1Fwd_add (u₁ u₂ : SmoothPer) :
    (∀ x, (step1Fwd ⟨fun y => u₁.1 y + u₂.1 y, u₁.2.1.add u₂.2.1, u₁.2.2.add u₂.2.2⟩).1.1 x =
      (step1Fwd u₁).1.1 x + (step1Fwd u₂).1.1 x) ∧
    (∀ x, (step1Fwd ⟨fun y => u₁.1 y + u₂.1 y, u₁.2.1.add u₂.2.1, u₁.2.2.add u₂.2.2⟩).2.1 x =
      (step1Fwd u₁).2.1 x + (step1Fwd u₂).2.1 x) := by
  refine ⟨fun _ => rfl, fun x => ?_⟩
  change (if x ∈ Ioo (0 : ℝ) 1 then
      (u₁.1 (x + 1) + u₂.1 (x + 1)) - perExt (fun y => u₁.1 y + u₂.1 y) (x + 1) else 0) =
    (if x ∈ Ioo (0 : ℝ) 1 then u₁.1 (x + 1) - perExt u₁.1 (x + 1) else 0) +
    (if x ∈ Ioo (0 : ℝ) 1 then u₂.1 (x + 1) - perExt u₂.1 (x + 1) else 0)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [hx, ↓reduceIte, perExt_add u₁.2.1 u₂.2.1]; ring
  · simp [hx]

private lemma step1Fwd_smul (c : ℝ) (u : SmoothPer) :
    (∀ x, (step1Fwd ⟨fun y => c * u.1 y, contDiff_const.mul u.2.1,
      fun y => by simp [u.2.2 y]⟩).1.1 x = c * (step1Fwd u).1.1 x) ∧
    (∀ x, (step1Fwd ⟨fun y => c * u.1 y, contDiff_const.mul u.2.1,
      fun y => by simp [u.2.2 y]⟩).2.1 x = c * (step1Fwd u).2.1 x) := by
  refine ⟨fun _ => rfl, fun x => ?_⟩
  change (if x ∈ Ioo (0 : ℝ) 1 then
      c * u.1 (x + 1) - perExt (fun y => c * u.1 y) (x + 1) else 0) =
    c * (if x ∈ Ioo (0 : ℝ) 1 then u.1 (x + 1) - perExt u.1 (x + 1) else 0)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [hx, ↓reduceIte, perExt_smul]; ring
  · simp [hx]

private lemma step2Fwd_add (f₁ f₂ : SmoothIcc) :
    (∀ x, (step2Fwd ⟨fun y => f₁.1 y + f₂.1 y, f₁.2.add f₂.2⟩).1.1 x =
      (step2Fwd f₁).1.1 x + (step2Fwd f₂).1.1 x) ∧
    (∀ x, (step2Fwd ⟨fun y => f₁.1 y + f₂.1 y, f₁.2.add f₂.2⟩).2.1 x =
      (step2Fwd f₁).2.1 x + (step2Fwd f₂).2.1 x) := by
  refine ⟨fun _ => rfl, fun x => ?_⟩
  let f12 : SmoothIcc := ⟨fun y => f₁.1 y + f₂.1 y, f₁.2.add f₂.2⟩
  let p1 := step2FwdAux f₁
  let p2 := step2FwdAux f₂
  let p12 := step2FwdAux f12
  have hpL : p12.1.1 = fun t => p1.1.1 t + p2.1.1 t := rfl
  have hpR : p12.2.1.1 = fun t => p1.2.1.1 t + p2.2.1.1 t := rfl
  have hpM : p12.2.2.1 = fun t => p1.2.2.1 t + p2.2.2.1 t := by
    ext t
    change (if t ∈ Ioo (0 : ℝ) 1 then
        (f₁.1 (1 / 3 + t / 3) + f₂.1 (1 / 3 + t / 3)) -
          extBoth (fun y => p1.1.1 y + p2.1.1 y) (1 + t) -
          extBoth (fun y => p1.2.1.1 y + p2.2.1.1 y) (t - 1) else 0) =
      (if t ∈ Ioo (0 : ℝ) 1 then
        f₁.1 (1 / 3 + t / 3) - extBoth p1.1.1 (1 + t) - extBoth p1.2.1.1 (t - 1) else 0) +
      (if t ∈ Ioo (0 : ℝ) 1 then
        f₂.1 (1 / 3 + t / 3) - extBoth p2.1.1 (1 + t) - extBoth p2.2.1.1 (t - 1) else 0)
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [ht, ↓reduceIte, extBoth_add p1.1.2 p2.1.2, extBoth_add p1.2.1.2 p2.2.1.2]; ring
    · simp [ht]
  change perExt p12.2.1.1 x + perZero p12.2.2.1 x =
    (perExt p1.2.1.1 x + perZero p1.2.2.1 x) + (perExt p2.2.1.1 x + perZero p2.2.2.1 x)
  rw [hpR, hpM, perExt_add p1.2.1.2 p2.2.1.2, perZero_add p1.2.2 p2.2.2]; ring

private lemma step2Fwd_smul (c : ℝ) (f : SmoothIcc) :
    (∀ x, (step2Fwd ⟨fun y => c * f.1 y, contDiff_const.mul f.2⟩).1.1 x =
      c * (step2Fwd f).1.1 x) ∧
    (∀ x, (step2Fwd ⟨fun y => c * f.1 y, contDiff_const.mul f.2⟩).2.1 x =
      c * (step2Fwd f).2.1 x) := by
  refine ⟨fun _ => rfl, fun x => ?_⟩
  let cf : SmoothIcc := ⟨fun y => c * f.1 y, contDiff_const.mul f.2⟩
  let p := step2FwdAux f
  let pc := step2FwdAux cf
  have hpR : pc.2.1.1 = fun t => c * p.2.1.1 t := rfl
  have hpM : pc.2.2.1 = fun t => c * p.2.2.1 t := by
    ext t
    change (if t ∈ Ioo (0 : ℝ) 1 then
        c * f.1 (1 / 3 + t / 3) - extBoth (fun y => c * p.1.1 y) (1 + t) -
          extBoth (fun y => c * p.2.1.1 y) (t - 1) else 0) =
      c * (if t ∈ Ioo (0 : ℝ) 1 then
        f.1 (1 / 3 + t / 3) - extBoth p.1.1 (1 + t) - extBoth p.2.1.1 (t - 1) else 0)
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [ht, ↓reduceIte, extBoth_smul]; ring
    · simp [ht]
  change perExt pc.2.1.1 x + perZero pc.2.2.1 x = c * (perExt p.2.1.1 x + perZero p.2.2.1 x)
  rw [hpR, hpM, perExt_smul, perZero_smul]; ring

private lemma step2Inv_add (f₁ f₂ : SmoothIcc) (u₁ u₂ : SmoothPer) (x : ℝ) :
    (step2Inv ⟨fun y => f₁.1 y + f₂.1 y, f₁.2.add f₂.2⟩
      ⟨fun y => u₁.1 y + u₂.1 y, u₁.2.1.add u₂.2.1, u₁.2.2.add u₂.2.2⟩).1 x =
      (step2Inv f₁ u₁).1 x + (step2Inv f₂ u₂).1 x := by
  have h1 := step1Fwd_add u₁ u₂
  let u12 : SmoothPer := ⟨fun y => u₁.1 y + u₂.1 y, u₁.2.1.add u₂.2.1, u₁.2.2.add u₂.2.2⟩
  have hq1 : (step1Fwd u12).1.1 = fun y => (step1Fwd u₁).1.1 y + (step1Fwd u₂).1.1 y := funext h1.1
  change extBoth (fun y => f₁.1 y + f₂.1 y) (3 * x) +
      extBoth (step1Fwd u12).1.1 (3 * x - 2) + (step1Fwd u12).2.1 (3 * x - 1) =
    (extBoth f₁.1 (3 * x) + extBoth (step1Fwd u₁).1.1 (3 * x - 2) + (step1Fwd u₁).2.1 (3 * x - 1)) +
    (extBoth f₂.1 (3 * x) + extBoth (step1Fwd u₂).1.1 (3 * x - 2) + (step1Fwd u₂).2.1 (3 * x - 1))
  rw [hq1, h1.2, extBoth_add f₁.2 f₂.2, extBoth_add (step1Fwd u₁).1.2 (step1Fwd u₂).1.2]; ring

private lemma step2Inv_smul (c : ℝ) (f : SmoothIcc) (u : SmoothPer) (x : ℝ) :
    (step2Inv ⟨fun y => c * f.1 y, contDiff_const.mul f.2⟩
      ⟨fun y => c * u.1 y, contDiff_const.mul u.2.1, fun y => by simp [u.2.2 y]⟩).1 x =
      c * (step2Inv f u).1 x := by
  have h1 := step1Fwd_smul c u
  let cu : SmoothPer := ⟨fun y => c * u.1 y, contDiff_const.mul u.2.1, fun y => by simp [u.2.2 y]⟩
  have hq1 : (step1Fwd cu).1.1 = fun y => c * (step1Fwd u).1.1 y := funext h1.1
  change extBoth (fun y => c * f.1 y) (3 * x) +
      extBoth (step1Fwd cu).1.1 (3 * x - 2) + (step1Fwd cu).2.1 (3 * x - 1) =
    c * (extBoth f.1 (3 * x) + extBoth (step1Fwd u).1.1 (3 * x - 2) + (step1Fwd u).2.1 (3 * x - 1))
  rw [hq1, h1.2, extBoth_smul, extBoth_smul]; ring

/-! #### 6C. Dyadic grid, base-2 pairing bijection, and Steps 3+4 (`SmoothZero ≃ RapidSeq`) -/

private def zToNat : ℤ ≃ ℕ where
  toFun m := if 0 ≤ m then 2 * m.toNat else 2 * (-m).toNat - 1
  invFun k := if k % 2 = 0 then ((k / 2 : ℕ) : ℤ) else - (((k / 2 + 1 : ℕ) : ℤ))
  left_inv m := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      exact Int.toNat_of_nonneg hm
    · have hneg : 0 < -m := by omega
      have h1 : (2 * (-m).toNat - 1) % 2 = 1 := by omega
      have h2 : (2 * (-m).toNat - 1) / 2 + 1 = (-m).toNat := by omega
      simp only [hm, ↓reduceIte, h1, h2, Int.toNat_of_nonneg hneg.le, neg_neg]
      norm_num
  right_inv k := by
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte, Int.natCast_nonneg, Int.toNat_natCast]; omega
    · have hneg : ¬ (0 : ℤ) ≤ - ((k / 2 + 1 : ℕ) : ℤ) := by omega
      simp only [hk, ↓reduceIte, hneg, neg_neg, Int.toNat_natCast]; omega

private def splitTwo (k : ℕ) : ℕ × ℕ :=
  if h0 : k = 0 then (0, 0)
  else if k % 2 = 0 then
    let p := splitTwo (k / 2)
    (p.1 + 1, p.2)
  else (0, k / 2)
termination_by k

private lemma splitTwo_spec : ∀ k : ℕ, 0 < k →
    2 ^ (splitTwo k).1 * (2 * (splitTwo k).2 + 1) = k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    unfold splitTwo
    have hne : k ≠ 0 := hk.ne'
    simp only [hne, ↓reduceDIte]
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte]
      have hlt : k / 2 < k := Nat.div_lt_self hk (by norm_num)
      have hpos : 0 < k / 2 := by omega
      have hih := ih (k / 2) hlt hpos
      rw [pow_succ', mul_assoc, hih]
      omega
    · simp only [he, ↓reduceIte, pow_zero, one_mul]; omega

private lemma splitTwo_unique : ∀ a₁ b₁ a₂ b₂ : ℕ,
    2 ^ a₁ * (2 * b₁ + 1) = 2 ^ a₂ * (2 * b₂ + 1) → a₁ = a₂ ∧ b₁ = b₂ := by
  intro a₁
  induction a₁ with
  | zero =>
    intro b₁ a₂ b₂ h
    cases a₂ with
    | zero => simp only [pow_zero, one_mul] at h; omega
    | succ a₂ =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ a₁ ih =>
    intro b₁ a₂ b₂ h
    cases a₂ with
    | zero =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    | succ a₂ =>
      simp only [pow_succ', mul_assoc] at h
      have h' : 2 ^ a₁ * (2 * b₁ + 1) = 2 ^ a₂ * (2 * b₂ + 1) := by omega
      obtain ⟨ha, hb⟩ := ih b₁ a₂ b₂ h'
      exact ⟨by omega, hb⟩

private noncomputable def pairBiject : ℕ × ℕ ≃ ℕ :=
  Equiv.ofBijective (fun p : ℕ × ℕ => 2 ^ p.1 * (2 * p.2 + 1) - 1)
    ⟨fun p q hpq => by
      dsimp only at hpq
      have hp : 1 ≤ 2 ^ p.1 * (2 * p.2 + 1) := Nat.succ_le_of_lt (by positivity)
      have hq : 1 ≤ 2 ^ q.1 * (2 * q.2 + 1) := Nat.succ_le_of_lt (by positivity)
      have heq : 2 ^ p.1 * (2 * p.2 + 1) = 2 ^ q.1 * (2 * q.2 + 1) := by omega
      obtain ⟨h1, h2⟩ := splitTwo_unique _ _ _ _ heq
      exact Prod.ext h1 h2,
     fun N => ⟨splitTwo (N + 1), by
      dsimp only
      rw [splitTwo_spec (N + 1) (Nat.succ_pos N)]; omega⟩⟩

private noncomputable def dyadBiject : ℤ × ℕ ≃ ℕ :=
  (zToNat.prodCongr (Equiv.refl ℕ)).trans pairBiject

private lemma dyadBiject_bounds (m : ℤ) (n : ℕ) :
    (2 : ℝ) ^ (zToNat m) * ((n : ℝ) + 1) ≤ (dyadBiject (m, n) : ℝ) + 1 ∧
    (dyadBiject (m, n) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ (zToNat m) * ((n : ℝ) + 1) := by
  have hval : dyadBiject (m, n) + 1 = 2 ^ (zToNat m) * (2 * n + 1) := by
    change 2 ^ (zToNat m) * (2 * n + 1) - 1 + 1 = _
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have hvalR : (dyadBiject (m, n) : ℝ) + 1 = (2 : ℝ) ^ (zToNat m) * (2 * (n : ℝ) + 1) := by
    exact_mod_cast hval
  rw [hvalR]
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (zToNat m) := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor <;> nlinarith

private noncomputable def dyadPt (n : ℤ) : ℝ :=
  if 0 ≤ n then 1 - ((1 : ℝ) / 2) ^ (n.toNat + 1)
  else ((1 : ℝ) / 2) ^ ((-n).toNat + 1)

private noncomputable def dyadLen (n : ℤ) : ℝ := dyadPt (n + 1) - dyadPt n

private lemma dyadLen_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    dyadLen n = ((1 : ℝ) / 2) ^ (n.toNat + 2) := by
  have hn1 : 0 ≤ n + 1 := by omega
  have hto : (n + 1).toNat = n.toNat + 1 := by omega
  simp only [dyadLen, dyadPt, hn, hn1, ↓reduceIte, hto, pow_succ]
  ring

private lemma dyadLen_of_neg {n : ℤ} (hn : n < 0) :
    dyadLen n = ((1 : ℝ) / 2) ^ ((-n).toNat + 1) := by
  by_cases h1 : n = -1
  · subst h1; norm_num [dyadLen, dyadPt]
  · have hn1 : ¬ (0 : ℤ) ≤ n + 1 := by omega
    have hnot : ¬ (0 : ℤ) ≤ n := not_le.mpr hn
    have hto : (-(n + 1)).toNat + 1 = (-n).toNat := by omega
    simp only [dyadLen, dyadPt, hnot, hn1, ↓reduceIte, hto, pow_succ]
    ring

private lemma dyadLen_pos (n : ℤ) : 0 < dyadLen n := by
  by_cases hn : 0 ≤ n
  · rw [dyadLen_of_nonneg hn]; positivity
  · rw [dyadLen_of_neg (not_le.mp hn)]; positivity

private lemma dyadLen_le_quarter (n : ℤ) : dyadLen n ≤ 1 / 4 := by
  by_cases hn : 0 ≤ n
  · rw [dyadLen_of_nonneg hn]
    have : ((1 : ℝ) / 2) ^ (n.toNat + 2) ≤ ((1 : ℝ) / 2) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
  · have hlt : n < 0 := not_le.mp hn
    rw [dyadLen_of_neg hlt]
    have hge : 2 ≤ (-n).toNat + 1 := by omega
    have : ((1 : ℝ) / 2) ^ ((-n).toNat + 1) ≤ ((1 : ℝ) / 2) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
    linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]

private lemma dyadLen_ratio (n : ℤ) :
    dyadLen n ≤ 2 * dyadLen (n + 1) ∧ dyadLen (n + 1) ≤ 2 * dyadLen n := by
  by_cases hn : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    have hto : (n + 1).toNat = n.toNat + 1 := by omega
    rw [dyadLen_of_nonneg hn, dyadLen_of_nonneg hn1, hto,
      show n.toNat + 1 + 2 = (n.toNat + 2) + 1 by omega, pow_succ ((1 : ℝ) / 2) (n.toNat + 2)]
    have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ (n.toNat + 2) := by positivity
    constructor <;> linarith
  · have hlt : n < 0 := not_le.mp hn
    by_cases h1 : n = -1
    · subst h1; norm_num [dyadLen, dyadPt]
    · have hn1 : n + 1 < 0 := by omega
      have hto : (-(n + 1)).toNat + 1 = (-n).toNat := by omega
      rw [dyadLen_of_neg hlt, dyadLen_of_neg hn1, hto, pow_succ]
      have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ (-n).toNat := by positivity
      constructor <;> linarith

private lemma dyadPt_strictMono : StrictMono dyadPt :=
  strictMono_int_of_lt_succ fun n => by
    have := dyadLen_pos n; unfold dyadLen at this; linarith

private lemma dyadPt_mem_Ioo (n : ℤ) : dyadPt n ∈ Ioo (0 : ℝ) 1 := by
  by_cases hn : 0 ≤ n
  · simp only [dyadPt, hn, ↓reduceIte]
    have h1 : (0 : ℝ) < ((1 : ℝ) / 2) ^ (n.toNat + 1) := by positivity
    have h2 : ((1 : ℝ) / 2) ^ (n.toNat + 1) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ n.toNat + 1)).trans_eq
        (pow_one _)
    exact ⟨by linarith, by linarith⟩
  · simp only [dyadPt, hn, ↓reduceIte]
    have h1 : (0 : ℝ) < ((1 : ℝ) / 2) ^ ((-n).toNat + 1) := by positivity
    have h2 : ((1 : ℝ) / 2) ^ ((-n).toNat + 1) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ (-n).toNat + 1)).trans_eq
        (pow_one _)
    exact ⟨h1, by linarith⟩

private lemma dyadLen_inv_bounds (m : ℤ) :
    (2 : ℝ) ^ (zToNat m) ≤ (dyadLen (2 * m))⁻¹ ∧ (dyadLen (2 * m))⁻¹ ≤ 8 * (2 : ℝ) ^ (zToNat m) ∧
    (2 : ℝ) ^ (zToNat m) ≤ (dyadLen (2 * m + 1))⁻¹ ∧
      (dyadLen (2 * m + 1))⁻¹ ≤ 8 * (2 : ℝ) ^ (zToNat m) := by
  have hinv_half : ∀ k : ℕ, (((1 : ℝ) / 2) ^ k)⁻¹ = (2 : ℝ) ^ k := fun k => by
    rw [one_div, inv_pow, inv_inv]
  by_cases hm : 0 ≤ m
  · have h2m : 0 ≤ 2 * m := by omega
    have h2m1 : 0 ≤ 2 * m + 1 := by omega
    have hz : zToNat m = 2 * m.toNat := by simp [zToNat, hm]
    have ht1 : (2 * m).toNat + 2 = 2 * m.toNat + 2 := by omega
    have ht2 : (2 * m + 1).toNat + 2 = 2 * m.toNat + 3 := by omega
    rw [dyadLen_of_nonneg h2m, dyadLen_of_nonneg h2m1, hinv_half, hinv_half, hz, ht1, ht2,
      pow_add, pow_add]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m.toNat) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (norm_num; try linarith)
  · have hlt : m < 0 := not_le.mp hm
    have h2m : 2 * m < 0 := by omega
    have h2m1 : 2 * m + 1 < 0 := by omega
    have hz : zToNat m = 2 * (-m).toNat - 1 := by simp [zToNat, hm]
    have ht1 : (-(2 * m)).toNat + 1 = (2 * (-m).toNat - 1) + 2 := by omega
    have ht2 : (-(2 * m + 1)).toNat + 1 = (2 * (-m).toNat - 1) + 1 := by omega
    rw [dyadLen_of_neg h2m, dyadLen_of_neg h2m1, hinv_half, hinv_half, hz, ht1, ht2,
      pow_add, pow_add]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (-m).toNat - 1) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (norm_num; try linarith)

private lemma dyad_dist_bound (n : ℤ) {x : ℝ} (hx : x ∈ Icc (dyadPt n) (dyadPt (n + 1))) :
    (n < 0 → x ∈ Icc (0 : ℝ) (1 / 2) ∧ x ≤ 2 * dyadLen n) ∧
    (0 ≤ n → x ∈ Icc (1 / 2 : ℝ) 1 ∧ 1 - x ≤ 2 * dyadLen n) := by
  constructor
  · intro hn
    have hpt1 : dyadPt (n + 1) = 2 * dyadLen n := by
      rw [dyadLen_of_neg hn]
      by_cases h1 : n = -1
      · subst h1; norm_num [dyadPt]
      · have hn1 : ¬ (0 : ℤ) ≤ n + 1 := by omega
        have hto : (-(n + 1)).toNat + 1 = (-n).toNat := by omega
        simp only [dyadPt, hn1, ↓reduceIte, hto, pow_succ]; ring
    have hpt0 : 0 ≤ dyadPt n := (dyadPt_mem_Ioo n).1.le
    have hhalf : dyadPt (n + 1) ≤ 1 / 2 := by
      rw [hpt1]; linarith [dyadLen_le_quarter n]
    exact ⟨⟨hpt0.trans hx.1, hx.2.trans hhalf⟩, hx.2.trans_eq hpt1⟩
  · intro hn
    have hpt0 : 1 - dyadPt n = 2 * dyadLen n := by
      rw [dyadLen_of_nonneg hn]
      simp only [dyadPt, hn, ↓reduceIte, pow_succ]; ring
    have hpt1 : dyadPt (n + 1) ≤ 1 := (dyadPt_mem_Ioo (n + 1)).2.le
    have hhalf : 1 / 2 ≤ dyadPt n := by linarith [dyadLen_le_quarter n]
    exact ⟨⟨hhalf.trans hx.1, hx.2.trans hpt1⟩, by linarith [hx.1]⟩

private lemma dyad_partition {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ n : ℤ, x ∈ Ico (dyadPt n) (dyadPt (n + 1)) := by
  by_cases hhalf : x < 1 / 2
  · have hex : ∃ r : ℕ, ((1 : ℝ) / 2) ^ (r + 2) ≤ x := by
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / x)
      refine ⟨r, ?_⟩
      have h1 : (1 / x) < (2 : ℝ) ^ (r + 2) := by
        have h2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
        have h3 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 2) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      have h4 := (div_lt_iff₀ hx.1).mp h1
      linarith
    classical
    have hr : ((1 : ℝ) / 2) ^ (Nat.find hex + 2) ≤ x := Nat.find_spec hex
    generalize hr_eq : Nat.find hex = r at hr
    refine ⟨- ((r + 1 : ℕ) : ℤ), ?_, ?_⟩
    · have hnot : ¬ (0 : ℤ) ≤ - ((r + 1 : ℕ) : ℤ) := by omega
      simp only [dyadPt, hnot, ↓reduceIte, neg_neg, Int.toNat_natCast]
      exact hr
    · cases r with
      | zero =>
        change x < dyadPt 0
        norm_num [dyadPt]; exact hhalf
      | succ r' =>
        have hmin : ¬ ((1 : ℝ) / 2) ^ (r' + 2) ≤ x :=
          Nat.find_min hex (hr_eq.symm ▸ Nat.lt_succ_self r')
        have hnot : ¬ (0 : ℤ) ≤ - ((r' + 2 : ℕ) : ℤ) + 1 := by omega
        have hto : (- (- ((r' + 2 : ℕ) : ℤ) + 1)).toNat + 1 = r' + 2 := by omega
        simp only [dyadPt, hnot, ↓reduceIte, hto]
        exact not_le.mp hmin
  · have hge : 1 / 2 ≤ x := not_lt.mp hhalf
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hex : ∃ r : ℕ, ((1 : ℝ) / 2) ^ (r + 2) < 1 - x := by
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / (1 - x))
      refine ⟨r, ?_⟩
      have h1 : 1 / (1 - x) < (2 : ℝ) ^ (r + 2) := by
        have h2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
        have h3 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 2) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)]
      linarith [(div_lt_iff₀ h1x).mp h1]
    classical
    have hr : ((1 : ℝ) / 2) ^ (Nat.find hex + 2) < 1 - x := Nat.find_spec hex
    generalize hr_eq : Nat.find hex = r at hr
    refine ⟨(r : ℤ), ?_, ?_⟩
    · cases r with
      | zero =>
        norm_num [dyadPt]; exact hge
      | succ r' =>
        have hmin : ¬ ((1 : ℝ) / 2) ^ (r' + 2) < 1 - x :=
          Nat.find_min hex (hr_eq.symm ▸ Nat.lt_succ_self r')
        simp only [dyadPt, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
        linarith [not_lt.mp hmin]
    · have h0 : (0 : ℤ) ≤ (r : ℤ) + 1 := by omega
      have hto : ((r : ℤ) + 1).toNat = r + 1 := by omega
      simp only [dyadPt, h0, ↓reduceIte, hto]
      linarith

private lemma summable_half_pow_zToNat :
    Summable (fun m : ℤ => ((1 : ℝ) / 2) ^ (zToNat m)) :=
  (zToNat.summable_iff).mpr summable_geometric_two

private lemma dyadIoc_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint fun n : ℤ => Ioc (dyadPt n) (dyadPt (n + 1))) := by
  intro n₁ n₂ hne
  change Disjoint (Ioc (dyadPt n₁) (dyadPt (n₁ + 1))) (Ioc (dyadPt n₂) (dyadPt (n₂ + 1)))
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : dyadPt (n₁ + 1) ≤ dyadPt n₂ := dyadPt_strictMono.monotone (by omega)
    linarith [hx₁.2, hx₂.1]
  · have hle : dyadPt (n₂ + 1) ≤ dyadPt n₁ := dyadPt_strictMono.monotone (by omega)
    linarith [hx₂.2, hx₁.1]

private noncomputable def midEven (m : ℤ) : ℝ :=
  dyadPt (2 * m) + dyadLen (2 * m) / 2

private lemma midEven_bounds (m : ℤ) :
    dyadPt (2 * m) < midEven m ∧
    midEven m < dyadPt (2 * m + 1) - dyadLen (2 * m + 1) / 8 ∧
    dyadPt (2 * m + 2) + dyadLen (2 * m + 1) / 8 < midEven (m + 1) := by
  have hL0 := dyadLen_pos (2 * m)
  have hL1 := dyadLen_pos (2 * m + 1)
  have hL2 := dyadLen_pos (2 * m + 2)
  have hr0 := (dyadLen_ratio (2 * m)).2
  have hr1 := (dyadLen_ratio (2 * m + 1)).1
  have hp0 : dyadPt (2 * m + 1) = dyadPt (2 * m) + dyadLen (2 * m) := by
    unfold dyadLen; ring
  have hp1 : dyadPt (2 * m + 2) = dyadPt (2 * m + 1) + dyadLen (2 * m + 1) := by
    unfold dyadLen; ring
  have hmid1 : midEven (m + 1) = dyadPt (2 * m + 2) + dyadLen (2 * m + 2) / 2 := by
    unfold midEven
    have heq : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [heq]
  have h1 : dyadLen (2 * m + 1) ≤ 2 * dyadLen (2 * m) := hr0
  have h2 : dyadLen (2 * m + 1) ≤ 2 * dyadLen (2 * m + 2) := by
    have heq : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [← heq]; exact hr1
  refine ⟨by unfold midEven; linarith, by unfold midEven; linarith, by rw [hmid1]; linarith⟩

private lemma midEven_strictMono : StrictMono midEven :=
  strictMono_int_of_lt_succ fun m => by
    have hb := midEven_bounds m
    have hL1 := dyadLen_pos (2 * m + 1)
    have hp1 : dyadPt (2 * m + 2) = dyadPt (2 * m + 1) + dyadLen (2 * m + 1) := by
      unfold dyadLen; ring
    linarith [hb.2.1, hb.2.2]

private lemma midEven_mem_Ioo (m : ℤ) : midEven m ∈ Ioo (0 : ℝ) 1 := by
  have h0 := dyadPt_mem_Ioo (2 * m)
  have h1 := dyadPt_mem_Ioo (2 * m + 1)
  have hL := dyadLen_pos (2 * m)
  have hp : dyadPt (2 * m + 1) = dyadPt (2 * m) + dyadLen (2 * m) := by
    unfold dyadLen; ring
  unfold midEven
  exact ⟨by linarith [h0.1], by linarith [h1.2]⟩

private noncomputable def oddExtTerm (m : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (dyadLen (2 * m + 1)))⁻¹ *
    extBoth f ((x - dyadPt (2 * m + 1)) / dyadLen (2 * m + 1))

private noncomputable def evenTerm (m : ℤ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (dyadLen (2 * m)))⁻¹ *
    g ((x - dyadPt (2 * m)) / dyadLen (2 * m))

private lemma contDiff_oddExtTerm (m : ℤ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (oddExtTerm m f) := by
  unfold oddExtTerm
  exact contDiff_const.mul ((contDiff_extBoth hf).comp
    ((contDiff_id.sub contDiff_const).div_const _))

private lemma contDiff_evenTerm (m : ℤ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (evenTerm m g) := by
  unfold evenTerm
  exact contDiff_const.mul (hg.comp ((contDiff_id.sub contDiff_const).div_const _))

private lemma iteratedDeriv_oddExtTerm (m : ℤ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (r : ℕ) (x : ℝ) :
    iteratedDeriv r (oddExtTerm m f) x =
      (Real.sqrt (dyadLen (2 * m + 1)))⁻¹ * ((dyadLen (2 * m + 1))⁻¹ ^ r *
        iteratedDeriv r (extBoth f) ((x - dyadPt (2 * m + 1)) / dyadLen (2 * m + 1))) := by
  have heq : oddExtTerm m f = fun y => (Real.sqrt (dyadLen (2 * m + 1)))⁻¹ *
      extBoth f ((dyadLen (2 * m + 1))⁻¹ * y + (- dyadPt (2 * m + 1) / dyadLen (2 * m + 1))) := by
    ext y; unfold oddExtTerm; congr 2; ring
  rw [heq, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_affine _ _ (contDiff_extBoth hf) r x]
  congr 3; ring

private lemma iteratedDeriv_evenTerm (m : ℤ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (r : ℕ) (x : ℝ) :
    iteratedDeriv r (evenTerm m g) x =
      (Real.sqrt (dyadLen (2 * m)))⁻¹ * ((dyadLen (2 * m))⁻¹ ^ r *
        iteratedDeriv r g ((x - dyadPt (2 * m)) / dyadLen (2 * m))) := by
  have heq : evenTerm m g = fun y => (Real.sqrt (dyadLen (2 * m)))⁻¹ *
      g ((dyadLen (2 * m))⁻¹ * y + (- dyadPt (2 * m) / dyadLen (2 * m))) := by
    ext y; unfold evenTerm; congr 2; ring
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine _ _ hg r x]
  congr 3; ring

private lemma oddExtTerm_eq_zero_of_notMem_mid (m : ℤ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∉ Ioo (midEven m) (midEven (m + 1))) : oddExtTerm m f x = 0 := by
  unfold oddExtTerm
  have hL := dyadLen_pos (2 * m + 1)
  have hb := midEven_bounds m
  have hp : dyadPt (2 * m + 2) = dyadPt (2 * m + 1) + dyadLen (2 * m + 1) := by
    unfold dyadLen; ring
  have hnot : (x - dyadPt (2 * m + 1)) / dyadLen (2 * m + 1) ∉ Ioo (-1 / 8 : ℝ) (9 / 8) := by
    intro hmem
    have h1 := (lt_div_iff₀ hL).mp hmem.1
    have h2 := (div_lt_iff₀ hL).mp hmem.2
    exact hx ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
  rw [extBoth_eq_zero_outside f hnot, mul_zero]

private lemma iteratedDeriv_oddExtTerm_eq_zero_of_notMem_mid (m : ℤ) (f : ℝ → ℝ) (r : ℕ)
    {x : ℝ} (hx : x ∉ Ioo (midEven m) (midEven (m + 1))) :
    iteratedDeriv r (oddExtTerm m f) x = 0 := by
  have hL := dyadLen_pos (2 * m + 1)
  have hb := midEven_bounds m
  have hp : dyadPt (2 * m + 2) = dyadPt (2 * m + 1) + dyadLen (2 * m + 1) := by
    unfold dyadLen; ring
  have hzero_lt : ∀ y < dyadPt (2 * m + 1) - dyadLen (2 * m + 1) / 8, oddExtTerm m f y = 0 := by
    intro y hy
    unfold oddExtTerm
    have hnot : (y - dyadPt (2 * m + 1)) / dyadLen (2 * m + 1) ∉ Ioo (-1 / 8 : ℝ) (9 / 8) := by
      intro hmem
      have := (lt_div_iff₀ hL).mp hmem.1
      linarith
    rw [extBoth_eq_zero_outside f hnot, mul_zero]
  have hzero_gt : ∀ y > dyadPt (2 * m + 2) + dyadLen (2 * m + 1) / 8, oddExtTerm m f y = 0 := by
    intro y hy
    unfold oddExtTerm
    have hnot : (y - dyadPt (2 * m + 1)) / dyadLen (2 * m + 1) ∉ Ioo (-1 / 8 : ℝ) (9 / 8) := by
      intro hmem
      have := (div_lt_iff₀ hL).mp hmem.2
      linarith
    rw [extBoth_eq_zero_outside f hnot, mul_zero]
  rcases le_or_gt x (midEven m) with hle | hgt
  · have hlt : x < dyadPt (2 * m + 1) - dyadLen (2 * m + 1) / 8 := lt_of_le_of_lt hle hb.2.1
    have hev : oddExtTerm m f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact hzero_lt y hy
    rw [hev.iteratedDeriv_eq r]; simp
  · have hge : midEven (m + 1) ≤ x := by
      by_contra hlt; exact hx ⟨hgt, not_le.mp hlt⟩
    have hgt2 : dyadPt (2 * m + 2) + dyadLen (2 * m + 1) / 8 < x := lt_of_lt_of_le hb.2.2 hge
    have hev : oddExtTerm m f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hgt2] with y hy
      exact hzero_gt y hy
    rw [hev.iteratedDeriv_eq r]; simp

private lemma evenTerm_eq_zero_of_notMem (m : ℤ) (g : SmoothZero) {x : ℝ}
    (hx : x ∉ Ioo (dyadPt (2 * m)) (dyadPt (2 * m + 1))) : evenTerm m g.1 x = 0 := by
  unfold evenTerm
  have hL := dyadLen_pos (2 * m)
  have hp : dyadPt (2 * m + 1) = dyadPt (2 * m) + dyadLen (2 * m) := by
    unfold dyadLen; ring
  have hnot : (x - dyadPt (2 * m)) / dyadLen (2 * m) ∉ Ioo (0 : ℝ) 1 := by
    intro hmem
    have h1 := (lt_div_iff₀ hL).mp hmem.1
    have h2 := (div_lt_iff₀ hL).mp hmem.2
    exact hx ⟨by linarith, by linarith⟩
  rw [g.2.2 _ hnot, mul_zero]

private lemma iteratedDeriv_evenTerm_eq_zero_of_notMem (m : ℤ) (g : SmoothZero) (r : ℕ) {x : ℝ}
    (hx : x ∉ Ioo (dyadPt (2 * m)) (dyadPt (2 * m + 1))) :
    iteratedDeriv r (evenTerm m g.1) x = 0 := by
  rw [iteratedDeriv_evenTerm m g.2.1 r x]
  have hL := dyadLen_pos (2 * m)
  have hp : dyadPt (2 * m + 1) = dyadPt (2 * m) + dyadLen (2 * m) := by
    unfold dyadLen; ring
  have hnot : (x - dyadPt (2 * m)) / dyadLen (2 * m) ∉ Ioo (0 : ℝ) 1 := by
    intro hmem
    have h1 := (lt_div_iff₀ hL).mp hmem.1
    have h2 := (div_lt_iff₀ hL).mp hmem.2
    exact hx ⟨by linarith, by linarith⟩
  rw [iteratedDeriv_eq_zero_of_notMem_Ioo g.2.1 g.2.2 r hnot, mul_zero, mul_zero]

private lemma oddExtTerm_eq_on_Icc (m : ℤ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Icc (dyadPt (2 * m + 1)) (dyadPt (2 * m + 2))) :
    oddExtTerm m f x = (Real.sqrt (dyadLen (2 * m + 1)))⁻¹ *
      f ((x - dyadPt (2 * m + 1)) / dyadLen (2 * m + 1)) := by
  unfold oddExtTerm
  have hL := dyadLen_pos (2 * m + 1)
  have hp : dyadPt (2 * m + 2) = dyadPt (2 * m + 1) + dyadLen (2 * m + 1) := by
    unfold dyadLen; ring
  have hmem : (x - dyadPt (2 * m + 1)) / dyadLen (2 * m + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hL.le, (div_le_one hL).mpr (by linarith [hx.2])⟩
  rw [extBoth_eq_on_Icc hmem]

private noncomputable def oddRes (h : SmoothZero) (m : ℤ) : SmoothIcc :=
  ⟨fun t => Real.sqrt (dyadLen (2 * m + 1)) * h.1 (dyadPt (2 * m + 1) + dyadLen (2 * m + 1) * t),
    contDiff_const.mul (h.2.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))⟩

private lemma oddExtTerm_oddRes_eq_on_Icc (h : SmoothZero) (m : ℤ) {x : ℝ}
    (hx : x ∈ Icc (dyadPt (2 * m + 1)) (dyadPt (2 * m + 2))) :
    oddExtTerm m (oddRes h m).1 x = h.1 x := by
  rw [oddExtTerm_eq_on_Icc m _ hx]
  have hL := dyadLen_pos (2 * m + 1)
  have hsq : Real.sqrt (dyadLen (2 * m + 1)) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  simp only [oddRes]
  rw [mul_div_cancel₀ _ hL.ne', add_sub_cancel, inv_mul_cancel_left₀ hsq]

private noncomputable def evenRes (h : SmoothZero) (m : ℤ) : SmoothZero := by
  let d : ℝ → ℝ := fun t =>
    let x := dyadPt (2 * m) + dyadLen (2 * m) * t
    Real.sqrt (dyadLen (2 * m)) *
      (h.1 x - oddExtTerm (m - 1) (oddRes h (m - 1)).1 x - oddExtTerm m (oddRes h m).1 x)
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := by
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => dyadPt (2 * m) + dyadLen (2 * m) * t) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact contDiff_const.mul (((h.2.1.comp haff).sub
      ((contDiff_oddExtTerm (m - 1) (oddRes h (m - 1)).2).comp haff)).sub
      ((contDiff_oddExtTerm m (oddRes h m).2).comp haff))
  have hL : ∀ t ∈ Icc (- (1 / 2 : ℝ)) 0, d t = 0 := by
    intro t ht
    let x := dyadPt (2 * m) + dyadLen (2 * m) * t
    have hL2m := dyadLen_pos (2 * m)
    have hrat : dyadLen (2 * m) ≤ 2 * dyadLen (2 * m - 1) := by
      have := (dyadLen_ratio (2 * m - 1)).2
      rwa [show 2 * m - 1 + 1 = 2 * m by omega] at this
    have hp_prev : dyadPt (2 * m) = dyadPt (2 * m - 1) + dyadLen (2 * m - 1) := by
      have : dyadLen (2 * m - 1) = dyadPt (2 * m) - dyadPt (2 * m - 1) := by
        unfold dyadLen; rw [show 2 * m - 1 + 1 = 2 * m by omega]
      linarith
    have hx_mem : x ∈ Icc (dyadPt (2 * (m - 1) + 1)) (dyadPt (2 * (m - 1) + 2)) := by
      rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega, show 2 * (m - 1) + 2 = 2 * m by omega]
      exact ⟨by nlinarith [ht.1, ht.2, hL2m, hrat, hp_prev],
        by nlinarith [ht.2, hL2m]⟩
    have hx_not : x ∉ Ioo (midEven m) (midEven (m + 1)) := by
      intro hm
      have := (midEven_bounds m).1
      have hxle : x ≤ dyadPt (2 * m) := by nlinarith [ht.2, hL2m]
      linarith [hm.1]
    change Real.sqrt (dyadLen (2 * m)) *
      (h.1 x - oddExtTerm (m - 1) (oddRes h (m - 1)).1 x - oddExtTerm m (oddRes h m).1 x) = 0
    rw [oddExtTerm_oddRes_eq_on_Icc h (m - 1) hx_mem,
      oddExtTerm_eq_zero_of_notMem_mid m _ hx_not]
    ring
  have hR : ∀ t ∈ Icc (1 : ℝ) (1 + 1 / 2), d t = 0 := by
    intro t ht
    let x := dyadPt (2 * m) + dyadLen (2 * m) * t
    have hL2m := dyadLen_pos (2 * m)
    have hrat : dyadLen (2 * m) ≤ 2 * dyadLen (2 * m + 1) := (dyadLen_ratio (2 * m)).1
    have hp0 : dyadPt (2 * m + 1) = dyadPt (2 * m) + dyadLen (2 * m) := by
      unfold dyadLen; ring
    have hp1 : dyadPt (2 * m + 2) = dyadPt (2 * m + 1) + dyadLen (2 * m + 1) := by
      unfold dyadLen; ring
    have hx_mem : x ∈ Icc (dyadPt (2 * m + 1)) (dyadPt (2 * m + 2)) :=
      ⟨by nlinarith [ht.1, hL2m, hp0], by nlinarith [ht.2, hL2m, hrat, hp0, hp1]⟩
    have hx_not : x ∉ Ioo (midEven (m - 1)) (midEven m) := by
      intro hm
      have hb := (midEven_bounds m).2.1
      have hL1 := dyadLen_pos (2 * m + 1)
      have hxge : dyadPt (2 * m + 1) ≤ x := hx_mem.1
      linarith [hm.2]
    change Real.sqrt (dyadLen (2 * m)) *
      (h.1 x - oddExtTerm (m - 1) (oddRes h (m - 1)).1 x - oddExtTerm m (oddRes h m).1 x) = 0
    rw [oddExtTerm_oddRes_eq_on_Icc h m hx_mem,
      oddExtTerm_eq_zero_of_notMem_mid (m - 1) _ (by rwa [show m - 1 + 1 = m by omega])]
    ring
  exact ⟨fun t => if t ∈ Ioo (0 : ℝ) 1 then d t else 0,
    contDiff_cut_Ioo hd (by norm_num) hL hR, fun t ht => if_neg ht⟩

private lemma integrableOn_flat_div_pow_zero (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg0 : ∀ r, iteratedDeriv r g 0 = 0) :
    IntegrableOn (fun x : ℝ => (g x) ^ 2 / x ^ (2 * m)) (Ioc (0 : ℝ) (1 / 2)) volume := by
  obtain ⟨M, hM_nn, hM⟩ := flat_bound_at_zero (m + 1) hg hg0
  refine Integrable.mono' (g := fun _ => M ^ 2) (integrableOn_const (by simp))
    (((hg.continuous.pow 2).measurable.div (continuous_pow (2 *
      m)).measurable).aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx_pos : 0 < x := hx.1
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans (by norm_num)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hx.1.le _))]
  have h1 : (g x) ^ 2 ≤ (M * x ^ (m + 1)) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg hM_nn (pow_nonneg hx.1.le _))]; exact hM x hx_mem)
  rw [div_le_iff₀ (pow_pos hx_pos _)]
  have hpow : (M * x ^ (m + 1)) ^ 2 = M ^ 2 * x ^ (2 * m) * x ^ 2 := by
    rw [mul_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega, pow_add]; ring
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  calc (g x) ^ 2 ≤ M ^ 2 * x ^ (2 * m) * x ^ 2 := by rwa [hpow] at h1
    _ ≤ M ^ 2 * x ^ (2 * m) * 1 := by gcongr
    _ = M ^ 2 * x ^ (2 * m) := mul_one _

private lemma integrableOn_flat_div_pow_one (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg1 : ∀ r, iteratedDeriv r g 1 = 0) :
    IntegrableOn (fun x : ℝ => (g x) ^ 2 / (1 - x) ^ (2 * m)) (Ioc (1 / 2 : ℝ) 1) volume := by
  let gRev : ℝ → ℝ := fun y => g (1 - y)
  have hgRev : ContDiff ℝ (⊤ : ℕ∞) gRev := hg.comp (contDiff_const.sub contDiff_id)
  have hgRev0 : ∀ r, iteratedDeriv r gRev 0 = 0 := fun r => by
    rw [iteratedDeriv_comp_one_sub hg r 0, sub_zero, hg1 r, mul_zero]
  obtain ⟨M, hM_nn, hM⟩ := flat_bound_at_zero (m + 1) hgRev hgRev0
  refine Integrable.mono' (g := fun _ => M ^ 2) (integrableOn_const (by simp))
    (((hg.continuous.pow 2).measurable.div
      ((continuous_const.sub continuous_id).pow (2 * m)).measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg h1x_nn _))]
  by_cases hx1 : x = 1
  · subst hx1
    have hg10 : g 1 = 0 := by simpa [iteratedDeriv_zero] using hg1 0
    simp [hg10, sq_nonneg]
  · have h1x_pos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
    have hy_mem : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨h1x_nn, by linarith [hx.1]⟩
    have hg_eq : g x = gRev (1 - x) := by simp [gRev]
    have h1 : (g x) ^ 2 ≤ (M * (1 - x) ^ (m + 1)) ^ 2 := by
      rw [hg_eq]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg hM_nn (pow_nonneg h1x_nn _))]; exact hM (1 - x) hy_mem)
    rw [div_le_iff₀ (pow_pos h1x_pos _)]
    have hpow : (M * (1 - x) ^ (m + 1)) ^ 2 = M ^ 2 * (1 - x) ^ (2 * m) * (1 - x) ^ 2 := by
      rw [mul_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega, pow_add]; ring
    have hy2 : (1 - x) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    calc (g x) ^ 2 ≤ M ^ 2 * (1 - x) ^ (2 * m) * (1 - x) ^ 2 := by rwa [hpow] at h1
      _ ≤ M ^ 2 * (1 - x) ^ (2 * m) * 1 := by gcongr
      _ = M ^ 2 * (1 - x) ^ (2 * m) := mul_one _

private lemma iteratedDeriv_comp_iteratedDeriv (f : ℝ → ℝ) :
    ∀ m n x, iteratedDeriv m (iteratedDeriv n f) x = iteratedDeriv (m + n) f x := by
  intro m
  induction m with
  | zero => intro n x; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro n x
    rw [iteratedDeriv_succ, show m + 1 + n = (m + n) + 1 by omega, iteratedDeriv_succ]
    congr 1; ext y; exact ih n y

private lemma normA_rescaled_finset_bound (k : ℕ) (h : SmoothZero) (F : Finset ℤ) :
    ∑ n ∈ F, (dyadLen n)⁻¹ ^ (2 * k) *
        normA k (fun t => Real.sqrt (dyadLen n) * h.1 (dyadPt n + dyadLen n * t)) ≤
      ((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1 := by
  -- Swap sum over n ∈ F and r : Fin (k + 1)
  have hswap : ∑ n ∈ F, (dyadLen n)⁻¹ ^ (2 * k) *
        normA k (fun t => Real.sqrt (dyadLen n) * h.1 (dyadPt n + dyadLen n * t)) =
      ∑ r : Fin (k + 1), ∑ n ∈ F, (dyadLen n)⁻¹ ^ (2 * (k - r.val)) *
        ∫ x in dyadPt n..dyadPt (n + 1), (iteratedDeriv r.val h.1 x) ^ 2 := by
    simp_rw [normA, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ => ?_
    have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
    have hL := dyadLen_pos n
    have heq_f : (fun u => Real.sqrt (dyadLen n) * h.1 (dyadPt n + dyadLen n * u)) =
        fun u => Real.sqrt (dyadLen n) * h.1 (dyadLen n * u + dyadPt n) := by
      ext u; ring_nf
    have hint_eq : ∫ t in (0 : ℝ)..1,
        (iteratedDeriv r.val (fun u => Real.sqrt (dyadLen n) *
          h.1 (dyadPt n + dyadLen n * u)) t) ^ 2 =
        (dyadLen n) ^ (2 * r.val + 1) *
          ∫ t in (0 : ℝ)..1, (iteratedDeriv r.val h.1 (dyadLen n * t + dyadPt n)) ^ 2 := by
      rw [heq_f, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine _ _ h.2.1 r.val t,
        mul_pow, mul_pow, Real.sq_sqrt hL.le, ← pow_mul, mul_comm r.val 2,
        pow_succ (dyadLen n) (2 * r.val)]
      ring
    have hcv := intervalIntegral.integral_comp_mul_add
      (fun x => (iteratedDeriv r.val h.1 x) ^ 2) hL.ne' (dyadPt n) (a := (0 : ℝ)) (b := 1)
    have hp1 : dyadLen n * 1 + dyadPt n = dyadPt (n + 1) := by unfold dyadLen; ring
    have hp0 : dyadLen n * 0 + dyadPt n = dyadPt n := by ring
    rw [hp0, hp1, smul_eq_mul] at hcv
    rw [hint_eq, hcv]
    have hpow : (dyadLen n)⁻¹ ^ (2 * k) * ((dyadLen n) ^ (2 * r.val + 1) * (dyadLen n)⁻¹) =
        (dyadLen n)⁻¹ ^ (2 * (k - r.val)) := by
      rw [show 2 * k = 2 * (k - r.val) + 2 * r.val by omega, pow_add, pow_succ]
      have hcancel : (dyadLen n)⁻¹ ^ (2 * r.val) * (dyadLen n) ^ (2 * r.val) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hL.ne', one_pow]
      have hcancel1 : dyadLen n * (dyadLen n)⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
      calc (dyadLen n)⁻¹ ^ (2 * (k - r.val)) * (dyadLen n)⁻¹ ^ (2 * r.val) *
            ((dyadLen n) ^ (2 * r.val) * dyadLen n * (dyadLen n)⁻¹)
          = (dyadLen n)⁻¹ ^ (2 * (k - r.val)) *
            ((dyadLen n)⁻¹ ^ (2 * r.val) * (dyadLen n) ^ (2 * r.val)) *
            (dyadLen n * (dyadLen n)⁻¹) := by ring
        _ = (dyadLen n)⁻¹ ^ (2 * (k - r.val)) := by rw [hcancel, hcancel1, mul_one, mul_one]
    rw [← mul_assoc, ← mul_assoc, mul_assoc ((dyadLen n)⁻¹ ^ (2 * k)), hpow]
  rw [hswap]
  have hr_bd : ∀ r : Fin (k + 1),
      ∑ n ∈ F, (dyadLen n)⁻¹ ^ (2 * (k - r.val)) *
        ∫ x in dyadPt n..dyadPt (n + 1), (iteratedDeriv r.val h.1 x) ^ 2 ≤
      (16 : ℝ) ^ k * normA k h.1 := by
    intro r
    let m := k - r.val
    let g := iteratedDeriv r.val h.1
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := cd_iteratedDeriv h.2.1 r.val
    have hg0 : ∀ s, iteratedDeriv s g 0 = 0 := fun s => by
      rw [iteratedDeriv_comp_iteratedDeriv]
      exact iteratedDeriv_eq_zero_of_notMem_Ioo h.2.1 h.2.2 _ (fun hm => lt_irrefl _ hm.1)
    have hg1 : ∀ s, iteratedDeriv s g 1 = 0 := fun s => by
      rw [iteratedDeriv_comp_iteratedDeriv]
      exact iteratedDeriv_eq_zero_of_notMem_Ioo h.2.1 h.2.2 _ (fun hm => lt_irrefl _ hm.2)
    have hsplit : ∑ n ∈ F, (dyadLen n)⁻¹ ^ (2 * m) *
          ∫ x in dyadPt n..dyadPt (n + 1), (g x) ^ 2 =
        (∑ n ∈ F.filter (· < (0 : ℤ)), (dyadLen n)⁻¹ ^ (2 * m) *
          ∫ x in dyadPt n..dyadPt (n + 1), (g x) ^ 2) +
        (∑ n ∈ F.filter (fun n => ¬ n < (0 : ℤ)), (dyadLen n)⁻¹ ^ (2 * m) *
          ∫ x in dyadPt n..dyadPt (n + 1), (g x) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not F _ _).symm
    rw [hsplit]
    -- Negative half: n < 0 inside (0, 1/2]
    have hneg : ∑ n ∈ F.filter (· < (0 : ℤ)), (dyadLen n)⁻¹ ^ (2 * m) *
          ∫ x in dyadPt n..dyadPt (n + 1), (g x) ^ 2 ≤
        (16 : ℝ) ^ m * ∫ x in (0 : ℝ)..(1 / 2), (iteratedDeriv m g x) ^ 2 := by
      have hint_all := integrableOn_flat_div_pow_zero m hg hg0
      have hterm : ∀ n ∈ F.filter (· < (0 : ℤ)),
          (dyadLen n)⁻¹ ^ (2 * m) * ∫ x in dyadPt n..dyadPt (n + 1), (g x) ^ 2 ≤
          (4 : ℝ) ^ m * ∫ x in Ioc (dyadPt n) (dyadPt (n + 1)), (g x) ^ 2 / x ^ (2 * m) := by
        intro n hn
        have hn_neg : n < 0 := (Finset.mem_filter.mp hn).2
        have hle : dyadPt n ≤ dyadPt (n + 1) := (dyadPt_strictMono (lt_add_one n)).le
        have hsub : Ioc (dyadPt n) (dyadPt (n + 1)) ⊆ Ioc (0 : ℝ) (1 / 2) := fun x hx =>
          ⟨lt_of_le_of_lt (dyadPt_mem_Ioo n).1.le hx.1,
            ((dyad_dist_bound n ⟨hx.1.le, hx.2⟩).1 hn_neg).1.2⟩
        rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_mono_on
          ((hg.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
            |>.const_mul _)
          ((hint_all.mono_set hsub).const_mul _) measurableSet_Ioc fun x hx => ?_
        have hdist := ((dyad_dist_bound n ⟨hx.1.le, hx.2⟩).1 hn_neg).2
        have hx_pos : 0 < x := lt_of_le_of_lt (dyadPt_mem_Ioo n).1.le hx.1
        have hL := dyadLen_pos n
        have hinv : (dyadLen n)⁻¹ ≤ 2 / x := by
          rw [inv_le_iff_one_le_mul₀ hL, div_mul_eq_mul_div, one_le_div hx_pos]; linarith
        have hpow : (dyadLen n)⁻¹ ^ (2 * m) ≤ (4 : ℝ) ^ m / x ^ (2 * m) := by
          calc (dyadLen n)⁻¹ ^ (2 * m) ≤ (2 / x) ^ (2 * m) :=
                pow_le_pow_left₀ (by positivity) hinv _
            _ = (2 : ℝ) ^ (2 * m) / x ^ (2 * m) := div_pow _ _ _
            _ = (4 : ℝ) ^ m / x ^ (2 * m) := by rw [pow_mul]; norm_num
        calc (dyadLen n)⁻¹ ^ (2 * m) * (g x) ^ 2
            ≤ ((4 : ℝ) ^ m / x ^ (2 * m)) * (g x) ^ 2 :=
              mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
          _ = (4 : ℝ) ^ m * ((g x) ^ 2 / x ^ (2 * m)) := by ring
      calc ∑ n ∈ F.filter (· < (0 : ℤ)), (dyadLen n)⁻¹ ^ (2 * m) *
            ∫ x in dyadPt n..dyadPt (n + 1), (g x) ^ 2
          ≤ ∑ n ∈ F.filter (· < (0 : ℤ)), (4 : ℝ) ^ m *
            ∫ x in Ioc (dyadPt n) (dyadPt (n + 1)), (g x) ^ 2 / x ^ (2 * m) :=
            Finset.sum_le_sum hterm
        _ = (4 : ℝ) ^ m * ∑ n ∈ F.filter (· < (0 : ℤ)),
            ∫ x in Ioc (dyadPt n) (dyadPt (n + 1)), (g x) ^ 2 / x ^ (2 * m) :=
            (Finset.mul_sum _ _ _).symm
        _ = (4 : ℝ) ^ m * ∫ x in ⋃ n ∈ F.filter (· < (0 : ℤ)), Ioc (dyadPt n) (dyadPt (n + 1)),
            (g x) ^ 2 / x ^ (2 * m) := by
            rw [MeasureTheory.integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc)
              (fun a _ b _ hne => dyadIoc_pairwise_disjoint hne) fun n hn =>
                hint_all.mono_set (fun x hx =>
                  ⟨lt_of_le_of_lt (dyadPt_mem_Ioo n).1.le hx.1,
                    ((dyad_dist_bound n ⟨hx.1.le, hx.2⟩).1 (Finset.mem_filter.mp hn).2).1.2⟩)]
        _ ≤ (4 : ℝ) ^ m * ∫ x in Ioc (0 : ℝ) (1 / 2), (g x) ^ 2 / x ^ (2 * m) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine MeasureTheory.setIntegral_mono_set hint_all
              (Eventually.of_forall fun x => div_nonneg (sq_nonneg _)
                (Even.pow_nonneg (even_two_mul m) x))
              (Eventually.of_forall fun x hx => ?_)
            change x ∈ ⋃ n ∈ F.filter (· < (0 : ℤ)), Ioc (dyadPt n) (dyadPt (n + 1)) at hx
            rw [Set.mem_iUnion₂] at hx
            obtain ⟨n, hn_mem, hx_n⟩ := hx
            have hn_neg : n < 0 := (Finset.mem_filter.mp hn_mem).2
            exact ⟨lt_of_le_of_lt (dyadPt_mem_Ioo n).1.le hx_n.1,
              ((dyad_dist_bound n ⟨hx_n.1.le, hx_n.2⟩).1 hn_neg).1.2⟩
        _ = (4 : ℝ) ^ m * ∫ x in (0 : ℝ)..(1 / 2), (g x) ^ 2 / x ^ (2 * m) := by
            rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m * ∫ x in (0 : ℝ)..(1 / 2), (iteratedDeriv m g x) ^ 2) :=
            mul_le_mul_of_nonneg_left (hardy_iterated_zero m hg hg0) (by positivity)
        _ = (16 : ℝ) ^ m * ∫ x in (0 : ℝ)..(1 / 2), (iteratedDeriv m g x) ^ 2 := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    -- Nonnegative half: n ≥ 0 inside (1/2, 1]
    have hpos : ∑ n ∈ F.filter (fun n => ¬ n < (0 : ℤ)), (dyadLen n)⁻¹ ^ (2 * m) *
          ∫ x in dyadPt n..dyadPt (n + 1), (g x) ^ 2 ≤
        (16 : ℝ) ^ m * ∫ x in (1 / 2 : ℝ)..1, (iteratedDeriv m g x) ^ 2 := by
      have hint_all := integrableOn_flat_div_pow_one m hg hg1
      have hterm : ∀ n ∈ F.filter (fun n => ¬ n < (0 : ℤ)),
          (dyadLen n)⁻¹ ^ (2 * m) * ∫ x in dyadPt n..dyadPt (n + 1), (g x) ^ 2 ≤
          (4 : ℝ) ^ m * ∫ x in Ioc (dyadPt n) (dyadPt (n + 1)), (g x) ^ 2 / (1 - x) ^ (2 * m) := by
        intro n hn
        have hn_ge : 0 ≤ n := not_lt.mp (Finset.mem_filter.mp hn).2
        have hle : dyadPt n ≤ dyadPt (n + 1) := (dyadPt_strictMono (lt_add_one n)).le
        have hsub : Ioc (dyadPt n) (dyadPt (n + 1)) ⊆ Ioc (1 / 2 : ℝ) 1 := fun x hx => by
          have h12 : (1 / 2 : ℝ) ≤ dyadPt n := by
            have := (dyad_dist_bound n ⟨le_refl _, hle⟩).2 hn_ge
            exact this.1.1
          exact ⟨lt_of_le_of_lt h12 hx.1, ((dyad_dist_bound n ⟨hx.1.le, hx.2⟩).2 hn_ge).1.2⟩
        rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_mono_on
          ((hg.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
            |>.const_mul _)
          ((hint_all.mono_set hsub).const_mul _) measurableSet_Ioc fun x hx => ?_
        have hdist := ((dyad_dist_bound n ⟨hx.1.le, hx.2⟩).2 hn_ge).2
        have h1x_pos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 (dyadPt_mem_Ioo (n + 1)).2)
        have hL := dyadLen_pos n
        have hinv : (dyadLen n)⁻¹ ≤ 2 / (1 - x) := by
          rw [inv_le_iff_one_le_mul₀ hL, div_mul_eq_mul_div, one_le_div h1x_pos]; linarith
        have hpow : (dyadLen n)⁻¹ ^ (2 * m) ≤ (4 : ℝ) ^ m / (1 - x) ^ (2 * m) := by
          calc (dyadLen n)⁻¹ ^ (2 * m) ≤ (2 / (1 - x)) ^ (2 * m) :=
                pow_le_pow_left₀ (by positivity) hinv _
            _ = (2 : ℝ) ^ (2 * m) / (1 - x) ^ (2 * m) := div_pow _ _ _
            _ = (4 : ℝ) ^ m / (1 - x) ^ (2 * m) := by rw [pow_mul]; norm_num
        calc (dyadLen n)⁻¹ ^ (2 * m) * (g x) ^ 2
            ≤ ((4 : ℝ) ^ m / (1 - x) ^ (2 * m)) * (g x) ^ 2 :=
              mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
          _ = (4 : ℝ) ^ m * ((g x) ^ 2 / (1 - x) ^ (2 * m)) := by ring
      calc ∑ n ∈ F.filter (fun n => ¬ n < (0 : ℤ)), (dyadLen n)⁻¹ ^ (2 * m) *
            ∫ x in dyadPt n..dyadPt (n + 1), (g x) ^ 2
          ≤ ∑ n ∈ F.filter (fun n => ¬ n < (0 : ℤ)), (4 : ℝ) ^ m *
            ∫ x in Ioc (dyadPt n) (dyadPt (n + 1)), (g x) ^ 2 / (1 - x) ^ (2 * m) :=
            Finset.sum_le_sum hterm
        _ = (4 : ℝ) ^ m * ∑ n ∈ F.filter (fun n => ¬ n < (0 : ℤ)),
            ∫ x in Ioc (dyadPt n) (dyadPt (n + 1)), (g x) ^ 2 / (1 - x) ^ (2 * m) :=
            (Finset.mul_sum _ _ _).symm
        _ = (4 : ℝ) ^ m *
            ∫ x in ⋃ n ∈ F.filter (fun n => ¬ n < (0 : ℤ)), Ioc (dyadPt n) (dyadPt (n + 1)),
              (g x) ^ 2 / (1 - x) ^ (2 * m) := by
            rw [MeasureTheory.integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc)
              (fun a _ b _ hne => dyadIoc_pairwise_disjoint hne) fun n hn => by
                have hn_ge : 0 ≤ n := not_lt.mp (Finset.mem_filter.mp hn).2
                have hle : dyadPt n ≤ dyadPt (n + 1) := (dyadPt_strictMono (lt_add_one n)).le
                refine hint_all.mono_set fun x hx => ?_
                have h12 : (1 / 2 : ℝ) ≤ dyadPt n :=
                  ((dyad_dist_bound n ⟨le_refl _, hle⟩).2 hn_ge).1.1
                exact ⟨lt_of_le_of_lt h12 hx.1,
                  ((dyad_dist_bound n ⟨hx.1.le, hx.2⟩).2 hn_ge).1.2⟩]
        _ ≤ (4 : ℝ) ^ m * ∫ x in Ioc (1 / 2 : ℝ) 1, (g x) ^ 2 / (1 - x) ^ (2 * m) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine MeasureTheory.setIntegral_mono_set hint_all
              (Eventually.of_forall fun x => div_nonneg (sq_nonneg _)
                (Even.pow_nonneg (even_two_mul m) _))
              (Eventually.of_forall fun x hx => ?_)
            change x ∈ ⋃ n ∈ F.filter (fun n => ¬ n < (0 : ℤ)),
              Ioc (dyadPt n) (dyadPt (n + 1)) at hx
            rw [Set.mem_iUnion₂] at hx
            obtain ⟨n, hn_mem, hx_n⟩ := hx
            have hn_ge : 0 ≤ n := not_lt.mp (Finset.mem_filter.mp hn_mem).2
            have hle : dyadPt n ≤ dyadPt (n + 1) := (dyadPt_strictMono (lt_add_one n)).le
            have h12 : (1 / 2 : ℝ) ≤ dyadPt n :=
              ((dyad_dist_bound n ⟨le_refl _, hle⟩).2 hn_ge).1.1
            exact ⟨lt_of_le_of_lt h12 hx_n.1,
              ((dyad_dist_bound n ⟨hx_n.1.le, hx_n.2⟩).2 hn_ge).1.2⟩
        _ = (4 : ℝ) ^ m * ∫ x in (1 / 2 : ℝ)..1, (g x) ^ 2 / (1 - x) ^ (2 * m) := by
            rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        _ ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m * ∫ x in (1 / 2 : ℝ)..1, (iteratedDeriv m g x) ^ 2) :=
            mul_le_mul_of_nonneg_left (hardy_iterated_one m hg hg1) (by positivity)
        _ = (16 : ℝ) ^ m * ∫ x in (1 / 2 : ℝ)..1, (iteratedDeriv m g x) ^ 2 := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    have hcomb : ((16 : ℝ) ^ m * ∫ x in (0 : ℝ)..(1 / 2), (iteratedDeriv m g x) ^ 2) +
        ((16 : ℝ) ^ m * ∫ x in (1 / 2 : ℝ)..1, (iteratedDeriv m g x) ^ 2) =
        (16 : ℝ) ^ m * ∫ x in (0 : ℝ)..1, (iteratedDeriv k h.1 x) ^ 2 := by
      have hgm : ∀ x, iteratedDeriv m g x = iteratedDeriv k h.1 x := fun x => by
        rw [iteratedDeriv_comp_iteratedDeriv, Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.isLt)]
      simp_rw [hgm]
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
        (f := fun x => (iteratedDeriv k h.1 x) ^ 2)
        ((cont_iteratedDeriv h.2.1 k).pow 2 |>.intervalIntegrable _ _)
        ((cont_iteratedDeriv h.2.1 k).pow 2 |>.intervalIntegrable _ _)]
    have hpow16 : (16 : ℝ) ^ m ≤ (16 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.sub_le k r.val)
    have hterm_k : ∫ x in (0 : ℝ)..1, (iteratedDeriv k h.1 x) ^ 2 ≤ normA k h.1 := by
      unfold normA
      have hmem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))) :=
        Finset.mem_univ _
      exact Finset.single_le_sum
        (f := fun j : Fin (k + 1) => ∫ x in (0 : ℝ)..1, (iteratedDeriv j.val h.1 x) ^ 2)
        (fun j _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _) hmem
    have hnn_int : 0 ≤ ∫ x in (0 : ℝ)..1, (iteratedDeriv k h.1 x) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    calc (∑ n ∈ F.filter (· < (0 : ℤ)), _) + (∑ n ∈ F.filter (fun n => ¬ n < (0 : ℤ)), _)
        ≤ ((16 : ℝ) ^ m * ∫ x in (0 : ℝ)..(1 / 2), (iteratedDeriv m g x) ^ 2) +
          ((16 : ℝ) ^ m * ∫ x in (1 / 2 : ℝ)..1, (iteratedDeriv m g x) ^ 2) := add_le_add hneg hpos
      _ = (16 : ℝ) ^ m * ∫ x in (0 : ℝ)..1, (iteratedDeriv k h.1 x) ^ 2 := hcomb
      _ ≤ (16 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, (iteratedDeriv k h.1 x) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow16 hnn_int
      _ ≤ (16 : ℝ) ^ k * normA k h.1 := mul_le_mul_of_nonneg_left hterm_k (by positivity)
  calc ∑ r : Fin (k + 1), ∑ n ∈ F, (dyadLen n)⁻¹ ^ (2 * (k - r.val)) *
        ∫ x in dyadPt n..dyadPt (n + 1), (iteratedDeriv r.val h.1 x) ^ 2
      ≤ ∑ _r : Fin (k + 1), (16 : ℝ) ^ k * normA k h.1 := Finset.sum_le_sum fun r _ => hr_bd r
    _ = ((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma normA_evenRes_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (h : SmoothZero) (m : ℤ),
      (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k (evenRes h m).1 ≤
        C * ((dyadLen (2 * m))⁻¹ ^ (2 * k) *
              normA k (fun t => Real.sqrt (dyadLen (2 * m)) *
                h.1 (dyadPt (2 * m) + dyadLen (2 * m) * t)) +
            (dyadLen (2 * m - 1))⁻¹ ^ (2 * k) * normA k (oddRes h (m - 1)).1 +
            (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1) := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := extBoth_sobolev_bound k
  refine ⟨4 + 4 * (16 : ℝ) ^ k * Ce, by positivity, fun h m => ?_⟩
  let f0 : ℝ → ℝ := fun t =>
    Real.sqrt (dyadLen (2 * m)) * h.1 (dyadPt (2 * m) + dyadLen (2 * m) * t)
  let fL : ℝ → ℝ := fun t =>
    - (Real.sqrt (dyadLen (2 * m)) *
      oddExtTerm (m - 1) (oddRes h (m - 1)).1 (dyadPt (2 * m) + dyadLen (2 * m) * t))
  let fR : ℝ → ℝ := fun t =>
    - (Real.sqrt (dyadLen (2 * m)) *
      oddExtTerm m (oddRes h m).1 (dyadPt (2 * m) + dyadLen (2 * m) * t))
  have haff : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => dyadPt (2 * m) + dyadLen (2 * m) * t) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hf0 : ContDiff ℝ (⊤ : ℕ∞) f0 := contDiff_const.mul (h.2.1.comp haff)
  have hfL : ContDiff ℝ (⊤ : ℕ∞) fL :=
    (contDiff_const.mul ((contDiff_oddExtTerm (m - 1) (oddRes h (m - 1)).2).comp haff)).neg
  have hfR : ContDiff ℝ (⊤ : ℕ∞) fR :=
    (contDiff_const.mul ((contDiff_oddExtTerm m (oddRes h m).2).comp haff)).neg
  have hcongr : normA k (evenRes h m).1 = normA k (fun t => (f0 t + fL t) + fR t) := by
    refine normA_congr_Icc k (evenRes h m).2.1 ((hf0.add hfL).add hfR) fun t ht => ?_
    by_cases ht_oo : t ∈ Ioo (0 : ℝ) 1
    · change (if t ∈ Ioo (0 : ℝ) 1 then _ else 0) = _
      simp only [ht_oo, ↓reduceIte, f0, fL, fR]; ring
    · -- At endpoints t = 0 or t = 1, both sides equal 0!
      have h0 : (evenRes h m).1 t = 0 := (evenRes h m).2.2 t ht_oo
      rw [h0]
      have hcont : Continuous (fun u => (f0 u + fL u) + fR u) := ((hf0.add hfL).add hfR).continuous
      have heq_oo : ∀ u ∈ Ioo (0 : ℝ) 1, (evenRes h m).1 u = (f0 u + fL u) + fR u := by
        intro u hu
        change (if u ∈ Ioo (0 : ℝ) 1 then _ else 0) = _
        simp only [hu, ↓reduceIte, f0, fL, fR]; ring
      -- Direct endpoint check: t = 0 or t = 1!
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · have hp0 : dyadPt (2 * m) + dyadLen (2 * m) * 0 = dyadPt (2 * m) := by ring
        have hx_mem : dyadPt (2 * m) ∈
            Icc (dyadPt (2 * (m - 1) + 1)) (dyadPt (2 * (m - 1) + 2)) := by
          rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega, show 2 * (m - 1) + 2 = 2 * m by omega]
          exact ⟨(dyadPt_strictMono (by omega : 2 * m - 1 < 2 * m)).le, le_refl _⟩
        have hx_not : dyadPt (2 * m) ∉ Ioo (midEven m) (midEven (m + 1)) := fun hm =>
          not_lt.mpr (midEven_bounds m).1.le hm.1
        simp only [f0, fL, fR, hp0, oddExtTerm_oddRes_eq_on_Icc h (m - 1) hx_mem,
          oddExtTerm_eq_zero_of_notMem_mid m _ hx_not]; ring
      · have ht1 : t = 1 := le_antisymm ht.2 (by by_contra hlt; exact ht_oo ⟨ht0, not_le.mp hlt⟩)
        subst ht1
        have hp1 : dyadPt (2 * m) + dyadLen (2 * m) * 1 = dyadPt (2 * m + 1) := by
          unfold dyadLen; ring
        have hx_mem : dyadPt (2 * m + 1) ∈ Icc (dyadPt (2 * m + 1)) (dyadPt (2 * m + 2)) :=
          ⟨le_refl _, (dyadPt_strictMono (by omega : 2 * m + 1 < 2 * m + 2)).le⟩
        have hx_not : dyadPt (2 * m + 1) ∉ Ioo (midEven (m - 1)) (midEven m) := fun hm => by
          have hb := (midEven_bounds m).2.1
          have hL1 := dyadLen_pos (2 * m + 1)
          linarith [hm.2]
        simp only [f0, fL, fR, hp1, oddExtTerm_oddRes_eq_on_Icc h m hx_mem,
          oddExtTerm_eq_zero_of_notMem_mid (m - 1) _ (by rwa [show m - 1 + 1 = m by omega])]; ring
  have hadd1 := normA_add_le k (hf0.add hfL) hfR
  have hadd2 := normA_add_le k hf0 hfL
  have hnorm_sum : normA k (evenRes h m).1 ≤ 4 * normA k f0 + 4 * normA k fL + 2 * normA k fR := by
    rw [hcongr]; linarith
  -- Bound normA k fL in terms of normA k (oddRes h (m - 1))
  have hfL_bd : (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k fL ≤
      (16 : ℝ) ^ k * Ce * ((dyadLen (2 * m - 1))⁻¹ ^ (2 * k) * normA k (oddRes h (m - 1)).1) := by
    have hL2m := dyadLen_pos (2 * m)
    have hLp := dyadLen_pos (2 * m - 1)
    have hrat_up : dyadLen (2 * m) ≤ 2 * dyadLen (2 * m - 1) := by
      have := (dyadLen_ratio (2 * m - 1)).2
      rwa [show 2 * m - 1 + 1 = 2 * m by omega] at this
    have hrat_dn : dyadLen (2 * m - 1) ≤ 2 * dyadLen (2 * m) := by
      have := (dyadLen_ratio (2 * m - 1)).1
      rwa [show 2 * m - 1 + 1 = 2 * m by omega] at this
    set a := dyadLen (2 * m) / dyadLen (2 * m - 1)
    have ha_pos : 0 < a := div_pos hL2m hLp
    have ha_le : a ≤ 2 := (div_le_iff₀ hLp).mpr hrat_up
    have ha_ge : 1 / 2 ≤ a := by rw [div_le_div_iff₀ (by norm_num) hLp]; linarith
    have hfL_eq : fL = fun t => (- Real.sqrt a) * extBoth (oddRes h (m - 1)).1 (a * t + 1) := by
      ext t
      simp only [fL, oddExtTerm, show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
      have harg : (dyadPt (2 * m) + dyadLen (2 * m) * t - dyadPt (2 * m - 1)) /
          dyadLen (2 * m - 1) = a * t + 1 := by
        have hlen : dyadPt (2 * m) - dyadPt (2 * m - 1) = dyadLen (2 * m - 1) := by
          unfold dyadLen; rw [show 2 * m - 1 + 1 = 2 * m by omega]
        simp only [a]; field_simp [hLp.ne']; linarith
      rw [harg, Real.sqrt_div hL2m.le, div_eq_mul_inv]
      ring
    have hnorm_fL : normA k fL ≤ (4 : ℝ) ^ k * Ce * normA k (oddRes h (m - 1)).1 := by
      have hstep : ∀ r : Fin (k + 1),
          ∫ t in (0 : ℝ)..1, (iteratedDeriv r.val fL t) ^ 2 ≤
            (4 : ℝ) ^ k * ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 := by
        intro r
        have hint_eq : ∫ t in (0 : ℝ)..1, (iteratedDeriv r.val fL t) ^ 2 =
            a ^ (2 * r.val + 1) * ∫ t in (0 : ℝ)..1,
              (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) (a * t + 1)) ^ 2 := by
          rw [hfL_eq, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [iteratedDeriv_const_mul_field,
            iteratedDeriv_comp_affine a 1 (contDiff_extBoth (oddRes h (m - 1)).2) r.val t,
            mul_pow, mul_pow, neg_sq, Real.sq_sqrt ha_pos.le, ← pow_mul, mul_comm r.val 2,
            pow_succ]; ring
        have hcv := intervalIntegral.integral_comp_mul_add
          (fun u => (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2)
          ha_pos.ne' 1 (a := (0 : ℝ)) (b := 1)
        simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hcv
        rw [hint_eq, hcv, pow_succ a (2 * r.val), mul_assoc (a ^ (2 * r.val)),
          ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha_pos.ne', one_mul]
        have hzero_hi : ∀ u > (9 / 8 : ℝ),
            iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u = 0 := by
          intro u hu
          have hev : extBoth (oddRes h (m - 1)).1 =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
            filter_upwards [Ioi_mem_nhds hu] with y hy
            exact extBoth_eq_zero_outside _ (fun hm => not_lt.mpr (le_of_lt hy) hm.2)
          rw [hev.iteratedDeriv_eq r.val]; simp
        have hsub_int : ∫ u in (1 : ℝ)..(a + 1),
            (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 ≤
            ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 := by
          have ha98 : (9 / 8 : ℝ) ≤ a + 1 := by linarith
          have hsplit := (intervalIntegral.integral_add_adjacent_intervals
            (μ := volume) (f := fun u => (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2)
            (a := (1 : ℝ)) (b := 9 / 8) (c := a + 1)
            ((cont_iteratedDeriv (contDiff_extBoth (oddRes h (m - 1)).2) r.val).pow 2
              |>.intervalIntegrable _ _)
            ((cont_iteratedDeriv (contDiff_extBoth (oddRes h (m - 1)).2) r.val).pow 2
              |>.intervalIntegrable _ _)).symm
          have htail : ∫ u in (9 / 8 : ℝ)..(a + 1),
              (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 = 0 := by
            rw [intervalIntegral.integral_of_le ha98, MeasureTheory.integral_Ioc_eq_integral_Ioo]
            have h0 : ∀ u ∈ Ioo (9 / 8 : ℝ) (a + 1),
                (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 = 0 := fun u hu => by
              rw [hzero_hi u hu.1]; norm_num
            rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]
          rw [hsplit, htail, add_zero, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤
            9 / 8),
            intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 9 / 8)]
          exact MeasureTheory.setIntegral_mono_set
            (((cont_iteratedDeriv (contDiff_extBoth (oddRes h
              (m - 1)).2) r.val).pow 2).integrableOn_Ioc)
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_left (by norm_num)))
        have hapow : a ^ (2 * r.val) ≤ (4 : ℝ) ^ k := by
          calc a ^ (2 * r.val) ≤ (2 : ℝ) ^ (2 * r.val) := pow_le_pow_left₀ ha_pos.le ha_le _
            _ = (4 : ℝ) ^ r.val := by rw [pow_mul]; norm_num
            _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
                (Nat.lt_succ_iff.mp r.isLt)
        have hnn : 0 ≤ ∫ u in (-1 / 8 : ℝ)..(9 / 8),
            (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        calc a ^ (2 * r.val) * ∫ u in (1 : ℝ)..(a + 1),
              (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2
            ≤ a ^ (2 * r.val) * ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 :=
              mul_le_mul_of_nonneg_left hsub_int (by positivity)
          _ ≤ (4 : ℝ) ^ k * ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 :=
              mul_le_mul_of_nonneg_right hapow hnn
      calc normA k fL
          ≤ ∑ r : Fin (k + 1), (4 : ℝ) ^ k * ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 :=
            Finset.sum_le_sum fun r _ => hstep r
        _ = (4 : ℝ) ^ k * ∑ r : Fin (k + 1), ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h (m - 1)).1) u) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (4 : ℝ) ^ k * (Ce * normA k (oddRes h (m - 1)).1) :=
            mul_le_mul_of_nonneg_left (hCe _ (oddRes h (m - 1)).2) (by positivity)
        _ = (4 : ℝ) ^ k * Ce * normA k (oddRes h (m - 1)).1 := by ring
    have hinv_le : (dyadLen (2 * m))⁻¹ ^ (2 * k) ≤
      (4 : ℝ) ^ k * (dyadLen (2 * m - 1))⁻¹ ^ (2 * k) := by
      have h1 : (dyadLen (2 * m))⁻¹ ≤ 2 * (dyadLen (2 * m - 1))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hL2m, mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc,
          one_le_div hLp]; linarith
      calc (dyadLen (2 * m))⁻¹ ^ (2 * k) ≤ (2 * (dyadLen (2 * m - 1))⁻¹) ^ (2 * k) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = (2 : ℝ) ^ (2 * k) * (dyadLen (2 * m - 1))⁻¹ ^ (2 * k) := mul_pow _ _ _
        _ = (4 : ℝ) ^ k * (dyadLen (2 * m - 1))⁻¹ ^ (2 * k) := by rw [pow_mul]; norm_num
    calc (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k fL
        ≤ ((4 : ℝ) ^ k * (dyadLen (2 * m - 1))⁻¹ ^ (2 * k)) *
            ((4 : ℝ) ^ k * Ce * normA k (oddRes h (m - 1)).1) :=
          mul_le_mul hinv_le hnorm_fL (normA_nonneg _ _) (by positivity)
      _ = ((4 : ℝ) ^ k * (4 : ℝ) ^ k) * Ce *
            ((dyadLen (2 * m - 1))⁻¹ ^ (2 * k) * normA k (oddRes h (m - 1)).1) := by ring
      _ = (16 : ℝ) ^ k * Ce *
            ((dyadLen (2 * m - 1))⁻¹ ^ (2 * k) * normA k (oddRes h (m - 1)).1) := by
          rw [← mul_pow]; norm_num
  -- Bound normA k fR in terms of normA k (oddRes h m)
  have hfR_bd : (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k fR ≤
      (16 : ℝ) ^ k * Ce * ((dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1) := by
    have hL2m := dyadLen_pos (2 * m)
    have hLn := dyadLen_pos (2 * m + 1)
    have hrat_up : dyadLen (2 * m) ≤ 2 * dyadLen (2 * m + 1) := (dyadLen_ratio (2 * m)).1
    have hrat_dn : dyadLen (2 * m + 1) ≤ 2 * dyadLen (2 * m) := (dyadLen_ratio (2 * m)).2
    set a := dyadLen (2 * m) / dyadLen (2 * m + 1)
    have ha_pos : 0 < a := div_pos hL2m hLn
    have ha_le : a ≤ 2 := (div_le_iff₀ hLn).mpr hrat_up
    have ha_ge : 1 / 2 ≤ a := by rw [div_le_div_iff₀ (by norm_num) hLn]; linarith
    have hfR_eq : fR = fun t => (- Real.sqrt a) * extBoth (oddRes h m).1 (a * t + (- a)) := by
      ext t
      simp only [fR, oddExtTerm]
      have harg : (dyadPt (2 * m) + dyadLen (2 * m) * t - dyadPt (2 * m + 1)) /
          dyadLen (2 * m + 1) = a * t + (- a) := by
        have hlen : dyadPt (2 * m + 1) - dyadPt (2 * m) = dyadLen (2 * m) := rfl
        simp only [a]; field_simp [hLn.ne']; linarith
      rw [harg, Real.sqrt_div hL2m.le, div_eq_mul_inv]
      ring
    have hnorm_fR : normA k fR ≤ (4 : ℝ) ^ k * Ce * normA k (oddRes h m).1 := by
      have hstep : ∀ r : Fin (k + 1),
          ∫ t in (0 : ℝ)..1, (iteratedDeriv r.val fR t) ^ 2 ≤
            (4 : ℝ) ^ k * ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 := by
        intro r
        have hint_eq : ∫ t in (0 : ℝ)..1, (iteratedDeriv r.val fR t) ^ 2 =
            a ^ (2 * r.val + 1) * ∫ t in (0 : ℝ)..1,
              (iteratedDeriv r.val (extBoth (oddRes h m).1) (a * t + (- a))) ^ 2 := by
          rw [hfR_eq, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [iteratedDeriv_const_mul_field,
            iteratedDeriv_comp_affine a (- a) (contDiff_extBoth (oddRes h m).2) r.val t,
            mul_pow, mul_pow, neg_sq, Real.sq_sqrt ha_pos.le, ← pow_mul, mul_comm r.val 2,
            pow_succ]; ring
        have hcv := intervalIntegral.integral_comp_mul_add
          (fun u => (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2)
          ha_pos.ne' (- a) (a := (0 : ℝ)) (b := 1)
        simp only [mul_zero, zero_add, mul_one, add_neg_cancel, smul_eq_mul] at hcv
        rw [hint_eq, hcv, pow_succ a (2 * r.val), mul_assoc (a ^ (2 * r.val)),
          ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha_pos.ne', one_mul]
        have hzero_lo : ∀ u < (-1 / 8 : ℝ),
            iteratedDeriv r.val (extBoth (oddRes h m).1) u = 0 := by
          intro u hu
          have hev : extBoth (oddRes h m).1 =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
            filter_upwards [Iio_mem_nhds hu] with y hy
            exact extBoth_eq_zero_outside _ (fun hm => not_lt.mpr (le_of_lt hy) hm.1)
          rw [hev.iteratedDeriv_eq r.val]; simp
        have hsub_int : ∫ u in (- a)..(0 : ℝ),
            (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 ≤
            ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 := by
          have ha18 : - a ≤ (-1 / 8 : ℝ) := by linarith
          have hsplit := (intervalIntegral.integral_add_adjacent_intervals
            (μ := volume) (f := fun u => (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2)
            (a := - a) (b := (-1 / 8 : ℝ)) (c := (0 : ℝ))
            ((cont_iteratedDeriv (contDiff_extBoth (oddRes h m).2) r.val).pow 2
              |>.intervalIntegrable _ _)
            ((cont_iteratedDeriv (contDiff_extBoth (oddRes h m).2) r.val).pow 2
              |>.intervalIntegrable _ _)).symm
          have hhead : ∫ u in (- a)..(-1 / 8 : ℝ),
              (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 = 0 := by
            rw [intervalIntegral.integral_of_le ha18, MeasureTheory.integral_Ioc_eq_integral_Ioo]
            have h0 : ∀ u ∈ Ioo (- a) (-1 / 8 : ℝ),
                (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 = 0 := fun u hu => by
              rw [hzero_lo u hu.2]; norm_num
            rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]
          rw [hsplit, hhead, zero_add, intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤
            0),
            intervalIntegral.integral_of_le (by norm_num : (-1 / 8 : ℝ) ≤ 9 / 8)]
          exact MeasureTheory.setIntegral_mono_set
            (((cont_iteratedDeriv (contDiff_extBoth (oddRes h m).2) r.val).pow 2).integrableOn_Ioc)
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_right (by norm_num)))
        have hapow : a ^ (2 * r.val) ≤ (4 : ℝ) ^ k := by
          calc a ^ (2 * r.val) ≤ (2 : ℝ) ^ (2 * r.val) := pow_le_pow_left₀ ha_pos.le ha_le _
            _ = (4 : ℝ) ^ r.val := by rw [pow_mul]; norm_num
            _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
                (Nat.lt_succ_iff.mp r.isLt)
        have hnn : 0 ≤ ∫ u in (-1 / 8 : ℝ)..(9 / 8),
            (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        calc a ^ (2 * r.val) * ∫ u in (- a)..(0 : ℝ),
              (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2
            ≤ a ^ (2 * r.val) * ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 :=
              mul_le_mul_of_nonneg_left hsub_int (by positivity)
          _ ≤ (4 : ℝ) ^ k * ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 :=
              mul_le_mul_of_nonneg_right hapow hnn
      calc normA k fR
          ≤ ∑ r : Fin (k + 1), (4 : ℝ) ^ k * ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 :=
            Finset.sum_le_sum fun r _ => hstep r
        _ = (4 : ℝ) ^ k * ∑ r : Fin (k + 1), ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth (oddRes h m).1) u) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (4 : ℝ) ^ k * (Ce * normA k (oddRes h m).1) :=
            mul_le_mul_of_nonneg_left (hCe _ (oddRes h m).2) (by positivity)
        _ = (4 : ℝ) ^ k * Ce * normA k (oddRes h m).1 := by ring
    have hinv_le : (dyadLen (2 * m))⁻¹ ^ (2 * k) ≤
      (4 : ℝ) ^ k * (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) := by
      have h1 : (dyadLen (2 * m))⁻¹ ≤ 2 * (dyadLen (2 * m + 1))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hL2m, mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc,
          one_le_div hLn]; linarith
      calc (dyadLen (2 * m))⁻¹ ^ (2 * k) ≤ (2 * (dyadLen (2 * m + 1))⁻¹) ^ (2 * k) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = (2 : ℝ) ^ (2 * k) * (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) := mul_pow _ _ _
        _ = (4 : ℝ) ^ k * (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) := by rw [pow_mul]; norm_num
    calc (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k fR
        ≤ ((4 : ℝ) ^ k * (dyadLen (2 * m + 1))⁻¹ ^ (2 * k)) *
            ((4 : ℝ) ^ k * Ce * normA k (oddRes h m).1) :=
          mul_le_mul hinv_le hnorm_fR (normA_nonneg _ _) (by positivity)
      _ = ((4 : ℝ) ^ k * (4 : ℝ) ^ k) * Ce *
            ((dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1) := by ring
      _ = (16 : ℝ) ^ k * Ce *
            ((dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1) := by
          rw [← mul_pow]; norm_num
  have hL2m_p := dyadLen_pos (2 * m)
  have hLp_p := dyadLen_pos (2 * m - 1)
  have hLn_p := dyadLen_pos (2 * m + 1)
  have hmul_sum : (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k (evenRes h m).1 ≤
      4 * ((dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k f0) +
      4 * ((dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k fL) +
      2 * ((dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k fR) := by
    have hnn : 0 ≤ (dyadLen (2 * m))⁻¹ ^ (2 * k) := by positivity
    have h := mul_le_mul_of_nonneg_left hnorm_sum hnn
    linarith
  have hnn0 : 0 ≤ (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k f0 :=
    mul_nonneg (by positivity) (normA_nonneg _ _)
  have hnnL : 0 ≤ (dyadLen (2 * m - 1))⁻¹ ^ (2 * k) * normA k (oddRes h (m - 1)).1 :=
    mul_nonneg (by positivity) (normA_nonneg _ _)
  have hnnR : 0 ≤ (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1 :=
    mul_nonneg (by positivity) (normA_nonneg _ _)
  have h4Ce : 0 ≤ 4 * (16 : ℝ) ^ k * Ce := by positivity
  nlinarith [hmul_sum, hfL_bd, hfR_bd, hnn0, hnnL, hnnR, h4Ce]

private noncomputable def step34FwdFun (h : SmoothZero) (N : ℕ) : ℝ :=
  let p := dyadBiject.symm N
  fCoeff (step1Inv (oddRes h p.1) (evenRes h p.1)).1 p.2

private lemma step34Fwd_summable_and_bound (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ h : SmoothZero,
      Summable (fun N : ℕ => (((N : ℝ) + 1) ^ k * step34FwdFun h N) ^ 2) ∧
      normS k (step34FwdFun h) ≤ C * normA k h.1 := by
  obtain ⟨cF, hcF_pos, _, _, hF⟩ := fCoeff_rapid_and_equiv k
  obtain ⟨C1, hC1_pos, hC1⟩ := step1Inv_bounds k
  obtain ⟨Cev, hCev_pos, hCev⟩ := normA_evenRes_le k
  let C_m : ℝ := cF⁻¹ * C1 * (1 + 3 * Cev) * (((k : ℝ) + 1) * (16 : ℝ) ^ k)
  let C_tot : ℝ := (4 : ℝ) ^ k * C_m
  have hCm_pos : 0 < C_m := by positivity
  refine ⟨C_tot, by positivity, fun h => ?_⟩
  let u : ℤ → SmoothPer := fun m => step1Inv (oddRes h m) (evenRes h m)
  have hfin : ∀ F : Finset ℤ,
      ∑ m ∈ F, ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (fCoeff (u m).1) ≤
        C_m * normA k h.1 := by
    intro F
    have hterm : ∀ m : ℤ,
        ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (fCoeff (u m).1) ≤
          cF⁻¹ * C1 * ((dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1 +
            (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k (evenRes h m).1) := by
      intro m
      have hfm := (hF (u m)).2.1
      have hS_le : normS k (fCoeff (u m).1) ≤ cF⁻¹ * normC k (u m).1 := by
        rw [← div_eq_inv_mul, le_div_iff₀ hcF_pos, mul_comm]; exact hfm
      have h1m := hC1 (oddRes h m) (evenRes h m)
      have hinv := dyadLen_inv_bounds m
      have h2m : ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) ≤ (dyadLen (2 * m))⁻¹ ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) hinv.1 _
      have h2m1 : ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) ≤ (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) hinv.2.2.1 _
      have hstep1 : normS k (fCoeff (u m).1) ≤
          cF⁻¹ * C1 * (normA k (oddRes h m).1 + normA k (evenRes h m).1) := by
        calc normS k (fCoeff (u m).1) ≤ cF⁻¹ * normC k (u m).1 := hS_le
          _ ≤ cF⁻¹ * (C1 * (normA k (oddRes h m).1 + normA k (evenRes h m).1)) :=
              mul_le_mul_of_nonneg_left h1m (by positivity)
          _ = cF⁻¹ * C1 * (normA k (oddRes h m).1 + normA k (evenRes h m).1) := by ring
      have hstep2 : ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
            (normA k (oddRes h m).1 + normA k (evenRes h m).1) ≤
          (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1 +
          (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k (evenRes h m).1 := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right h2m1 (normA_nonneg _ _))
          (mul_le_mul_of_nonneg_right h2m (normA_nonneg _ _))
      calc ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (fCoeff (u m).1)
          ≤ ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
              (cF⁻¹ * C1 * (normA k (oddRes h m).1 + normA k (evenRes h m).1)) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ = cF⁻¹ * C1 * (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
              (normA k (oddRes h m).1 + normA k (evenRes h m).1)) := by ring
        _ ≤ cF⁻¹ * C1 * ((dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1 +
              (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k (evenRes h m).1) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
    -- Bound the three Finset sums via normA_rescaled_finset_bound
    let res : ℤ → ℝ := fun n => (dyadLen n)⁻¹ ^ (2 * k) *
      normA k (fun t => Real.sqrt (dyadLen n) * h.1 (dyadPt n + dyadLen n * t))
    have hodd_sum : ∑ m ∈ F, (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1 ≤
        ((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1 := by
      have hinj : Function.Injective (fun m : ℤ => 2 * m + 1) := fun a b hab => by
        dsimp only at hab; omega
      have heq : ∑ m ∈ F, (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1 =
          ∑ n ∈ F.image (fun m : ℤ => 2 * m + 1), res n :=
        (Finset.sum_image (f := res) (fun a _ b _ hab => hinj hab)).symm
      rw [heq]; exact normA_rescaled_finset_bound k h _
    have hprev_sum : ∑ m ∈ F, (dyadLen (2 * m - 1))⁻¹ ^ (2 * k) * normA k (oddRes h (m - 1)).1 ≤
        ((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1 := by
      have hinj : Function.Injective (fun m : ℤ => 2 * m - 1) := fun a b hab => by
        dsimp only at hab; omega
      have heq : ∑ m ∈ F, (dyadLen (2 * m - 1))⁻¹ ^ (2 * k) * normA k (oddRes h (m - 1)).1 =
          ∑ n ∈ F.image (fun m : ℤ => 2 * m - 1), res n := by
        rw [Finset.sum_image (f := res) (fun a _ b _ hab => hinj hab)]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [res, oddRes, show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
      rw [heq]; exact normA_rescaled_finset_bound k h _
    have heven0_sum : ∑ m ∈ F, res (2 * m) ≤ ((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1 := by
      have hinj : Function.Injective (fun m : ℤ => 2 * m) := fun a b hab => by
        dsimp only at hab; omega
      rw [← Finset.sum_image (f := res) (fun a _ b _ hab => hinj hab)]
      exact normA_rescaled_finset_bound k h _
    have heven_sum : ∑ m ∈ F, (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k (evenRes h m).1 ≤
        3 * Cev * (((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1) := by
      calc ∑ m ∈ F, (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k (evenRes h m).1
          ≤ ∑ m ∈ F, Cev * (res (2 * m) +
              (dyadLen (2 * m - 1))⁻¹ ^ (2 * k) * normA k (oddRes h (m - 1)).1 +
              (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1) :=
            Finset.sum_le_sum fun m _ => hCev h m
        _ = Cev * ((∑ m ∈ F, res (2 * m)) +
            (∑ m ∈ F, (dyadLen (2 * m - 1))⁻¹ ^ (2 * k) * normA k (oddRes h (m - 1)).1) +
            (∑ m ∈ F, (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ Cev * (((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1 +
            ((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1 +
            ((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add heven0_sum hprev_sum) hodd_sum)
              hCev_pos.le
        _ = 3 * Cev * (((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1) := by ring
    calc ∑ m ∈ F, ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (fCoeff (u m).1)
        ≤ ∑ m ∈ F, cF⁻¹ * C1 *
            ((dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1 +
             (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k (evenRes h m).1) :=
          Finset.sum_le_sum fun m _ => hterm m
      _ = cF⁻¹ * C1 *
          ((∑ m ∈ F, (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) * normA k (oddRes h m).1) +
           (∑ m ∈ F, (dyadLen (2 * m))⁻¹ ^ (2 * k) * normA k (evenRes h m).1)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ cF⁻¹ * C1 * (((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1 +
            3 * Cev * (((k : ℝ) + 1) * (16 : ℝ) ^ k * normA k h.1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hodd_sum heven_sum) (by positivity)
      _ = C_m * normA k h.1 := by simp only [C_m]; ring
  have hsum_m : Summable (fun m : ℤ => ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
    normS k (fCoeff (u m).1)) :=
    summable_of_sum_le (fun m => mul_nonneg (by positivity) (normS_nonneg _ _)) hfin
  have htsum_m : ∑' m : ℤ, ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (fCoeff (u m).1) ≤
      C_m * normA k h.1 :=
    Real.tsum_le_of_sum_le (fun m => mul_nonneg (by positivity) (normS_nonneg _ _)) hfin
  -- Lift to ℤ × ℕ, then push across dyadBiject to ℕ!
  let G : ℤ × ℕ → ℝ := fun p => (((dyadBiject p : ℝ) + 1) ^ k * step34FwdFun h (dyadBiject p)) ^ 2
  let H : ℤ × ℕ → ℝ := fun p =>
    (4 : ℝ) ^ k * (((2 : ℝ) ^ (zToNat p.1)) ^ (2 * k) *
      (((p.2 : ℝ) + 1) ^ k * fCoeff (u p.1).1 p.2) ^ 2)
  have hH_row : ∀ m : ℤ, Summable (fun n : ℕ => H (m, n)) := fun m =>
    ((hF (u m)).1.mul_left (((2 : ℝ) ^ (zToNat m)) ^ (2 * k))).mul_left ((4 : ℝ) ^ k)
  have hH_sum : Summable H := by
    refine (summable_prod_of_nonneg (fun p => by
      dsimp only [H]; positivity)).mpr ⟨hH_row, ?_⟩
    have heq : (fun m : ℤ => ∑' n : ℕ, H (m, n)) =
        fun m : ℤ => (4 : ℝ) ^ k *
          (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (fCoeff (u m).1)) := by
      ext m; simp only [H, tsum_mul_left, normS]
    rw [heq]; exact hsum_m.mul_left _
  have hGH : ∀ p : ℤ × ℕ, G p ≤ H p := by
    intro ⟨m, n⟩
    have hcoeff : step34FwdFun h (dyadBiject (m, n)) = fCoeff (u m).1 n := by
      simp only [step34FwdFun, Equiv.symm_apply_apply, u]
    have hb := (dyadBiject_bounds m n).2
    have hpow : ((dyadBiject (m, n) : ℝ) + 1) ^ k ≤
        (2 * (2 : ℝ) ^ (zToNat m) * ((n : ℝ) + 1)) ^ k :=
      pow_le_pow_left₀ (by positivity) hb k
    have hsq : (((dyadBiject (m, n) : ℝ) + 1) ^ k) ^ 2 ≤
        (4 : ℝ) ^ k * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * (((n : ℝ) + 1) ^ k) ^ 2 := by
      calc (((dyadBiject (m, n) : ℝ) + 1) ^ k) ^ 2
          ≤ ((2 * (2 : ℝ) ^ (zToNat m) * ((n : ℝ) + 1)) ^ k) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hpow 2
        _ = (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * (((n : ℝ) + 1) ^ k) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
        _ = (4 : ℝ) ^ k * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * (((n : ℝ) + 1) ^ k) ^ 2 := by
            rw [pow_mul]; norm_num
    simp only [G, H, hcoeff, mul_pow]
    calc (((dyadBiject (m, n) : ℝ) + 1) ^ k) ^ 2 * (fCoeff (u m).1 n) ^ 2
        ≤ ((4 : ℝ) ^ k * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * (((n : ℝ) + 1) ^ k) ^ 2) *
            (fCoeff (u m).1 n) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (4 : ℝ) ^ k * (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
            ((((n : ℝ) + 1) ^ k) ^ 2 * (fCoeff (u m).1 n) ^ 2)) := by ring
  have hG_sum : Summable G := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hGH hH_sum
  have hN_sum : Summable (fun N : ℕ => (((N : ℝ) + 1) ^ k * step34FwdFun h N) ^ 2) :=
    (dyadBiject.summable_iff (f := fun N : ℕ => (((N : ℝ) +
      1) ^ k * step34FwdFun h N) ^ 2)).mp hG_sum
  refine ⟨hN_sum, ?_⟩
  have htsum_eq : normS k (step34FwdFun h) = ∑' p : ℤ × ℕ, G p :=
    (dyadBiject.tsum_eq (fun N : ℕ => (((N : ℝ) + 1) ^ k * step34FwdFun h N) ^ 2)).symm
  rw [htsum_eq]
  calc ∑' p : ℤ × ℕ, G p
      ≤ ∑' p : ℤ × ℕ, H p := hG_sum.tsum_le_tsum hGH hH_sum
    _ = ∑' m : ℤ, ∑' n : ℕ, H (m, n) := hH_sum.tsum_prod' hH_row
    _ = ∑' m : ℤ, (4 : ℝ) ^ k * (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (fCoeff (u m).1)) := by
        refine tsum_congr fun m => ?_
        simp only [H, tsum_mul_left, normS]
    _ = (4 : ℝ) ^ k * ∑' m : ℤ, ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (fCoeff (u m).1) :=
        tsum_mul_left
    _ ≤ (4 : ℝ) ^ k * (C_m * normA k h.1) := mul_le_mul_of_nonneg_left htsum_m (by positivity)
    _ = C_tot * normA k h.1 := by simp only [C_tot]; ring

private noncomputable def step34Fwd (h : SmoothZero) : RapidSeq :=
  ⟨step34FwdFun h, fun k => by
    obtain ⟨_, _, hk⟩ := step34Fwd_summable_and_bound k
    exact (hk h).1⟩

private lemma step34Fwd_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ h : SmoothZero, normS k (step34Fwd h).1 ≤ C * normA k h.1 := by
  obtain ⟨C, hC_pos, hC⟩ := step34Fwd_summable_and_bound k
  exact ⟨C, hC_pos, fun h => (hC h).2⟩

/-- Slice `s : RapidSeq` along `m : ℤ` via `dyadBiject`. -/
private noncomputable def rapidSlice (s : RapidSeq) (m : ℤ) : RapidSeq :=
  ⟨fun n => s.1 (dyadBiject (m, n)), fun k => by
    have hG : Summable (fun p : ℤ × ℕ =>
        (((dyadBiject p : ℝ) + 1) ^ k * s.1 (dyadBiject p)) ^ 2) :=
      (dyadBiject.summable_iff (f := fun N : ℕ => (((N : ℝ) + 1) ^ k * s.1 N) ^ 2)).mpr (s.2 k)
    have hrow := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hG).1 m
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hrow
    have hb := (dyadBiject_bounds m n).1
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (zToNat m) := one_le_pow₀ (by norm_num)
    have hle : (n : ℝ) + 1 ≤ (dyadBiject (m, n) : ℝ) + 1 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle k) 2) (sq_nonneg _)⟩

private lemma rapidSlice_global_bound (s : RapidSeq) (k : ℕ) :
    Summable (fun m : ℤ => ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1) ∧
    ∑' m : ℤ, ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1 ≤ normS k s.1 := by
  let G : ℤ × ℕ → ℝ := fun p => (((dyadBiject p : ℝ) + 1) ^ k * s.1 (dyadBiject p)) ^ 2
  have hG_sum : Summable G :=
    (dyadBiject.summable_iff (f := fun N : ℕ => (((N : ℝ) + 1) ^ k * s.1 N) ^ 2)).mpr (s.2 k)
  have hprod := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hG_sum
  have hle_row : ∀ m : ℤ,
      ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1 ≤ ∑' n : ℕ, G (m, n) := by
    intro m
    rw [normS, ← tsum_mul_left]
    refine ((rapidSlice s m).2 k |>.mul_left _).tsum_le_tsum (fun n => ?_) (hprod.1 m)
    have hb := (dyadBiject_bounds m n).1
    have hpow : ((2 : ℝ) ^ (zToNat m) * ((n : ℝ) + 1)) ^ k ≤ ((dyadBiject (m, n) : ℝ) + 1) ^ k :=
      pow_le_pow_left₀ (by positivity) hb k
    have hsq : ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * (((n : ℝ) + 1) ^ k) ^ 2 ≤
        (((dyadBiject (m, n) : ℝ) + 1) ^ k) ^ 2 := by
      calc ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * (((n : ℝ) + 1) ^ k) ^ 2
          = (((2 : ℝ) ^ (zToNat m) * ((n : ℝ) + 1)) ^ k) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul ((2 : ℝ) ^ (zToNat m)), mul_comm k 2]
        _ ≤ (((dyadBiject (m, n) : ℝ) + 1) ^ k) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hpow 2
    simp only [G, rapidSlice, mul_pow]
    calc ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * ((((n : ℝ) + 1) ^ k) ^ 2 * (s.1 (dyadBiject (m,
      n))) ^ 2)
        = (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * (((n : ℝ) + 1) ^ k) ^ 2) *
            (s.1 (dyadBiject (m, n))) ^ 2 := by ring
      _ ≤ (((dyadBiject (m, n) : ℝ) + 1) ^ k) ^ 2 * (s.1 (dyadBiject (m, n))) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsum : Summable (fun m : ℤ => ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
    normS k (rapidSlice s m).1) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (normS_nonneg _ _))
      hle_row hprod.2
  refine ⟨hsum, ?_⟩
  calc ∑' m : ℤ, ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1
      ≤ ∑' m : ℤ, ∑' n : ℕ, G (m, n) := hsum.tsum_le_tsum hle_row hprod.2
    _ = ∑' p : ℤ × ℕ, G p := (hG_sum.tsum_prod' hprod.1).symm
    _ = normS k s.1 := dyadBiject.tsum_eq (fun N : ℕ => (((N : ℝ) + 1) ^ k * s.1 N) ^ 2)

private lemma sup_extBoth_iteratedDeriv (r : ℕ) :
    ∃ C > (0 : ℝ), ∀ (f : SmoothIcc) (t : ℝ),
      (iteratedDeriv r (extBoth f.1) t) ^ 2 ≤ C * normA (r + 1) f.1 := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := extBoth_sobolev_bound (r + 1)
  refine ⟨4 * Ce, by positivity, fun f t => ?_⟩
  by_cases ht : t ∈ Icc (-1 / 8 : ℝ) (9 / 8)
  · let v : ℝ → ℝ := fun u => iteratedDeriv r (extBoth f.1) ((5 / 4 : ℝ) * u + (-1 / 8))
    have hv : ContDiff ℝ (⊤ : ℕ∞) v :=
      (cd_iteratedDeriv (contDiff_extBoth f.2) r).comp
        ((contDiff_const.mul contDiff_id).add contDiff_const)
    let u0 : ℝ := (4 / 5 : ℝ) * (t + 1 / 8)
    have hu0 : u0 ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [u0]; linarith [ht.1], by dsimp only [u0]; linarith [ht.2]⟩
    have hv0 : v u0 = iteratedDeriv r (extBoth f.1) t := by
      simp only [v, u0]; congr 1; ring
    have hsup := sup_le_sobolev1 hv hu0
    rw [hv0] at hsup
    have hI0 : ∫ u in (0 : ℝ)..1, (v u) ^ 2 =
        (4 / 5 : ℝ) * ∫ y in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r (extBoth f.1) y) ^ 2 := by
      have hcv := intervalIntegral.integral_comp_mul_add
        (fun y => (iteratedDeriv r (extBoth f.1) y) ^ 2)
        (by norm_num : (5 / 4 : ℝ) ≠ 0) (-1 / 8 : ℝ) (a := (0 : ℝ)) (b := 1)
      norm_num [smul_eq_mul] at hcv
      simpa only [v, neg_div] using hcv
    have hI1 : ∫ u in (0 : ℝ)..1, (deriv v u) ^ 2 =
        (5 / 4 : ℝ) * ∫ y in (-1 / 8 : ℝ)..(9 / 8),
          (iteratedDeriv (r + 1) (extBoth f.1) y) ^ 2 := by
      have hdv : ∀ u, deriv v u =
          (5 / 4 : ℝ) * iteratedDeriv (r + 1) (extBoth f.1) ((5 / 4 : ℝ) * u + (-1 / 8)) := by
        intro u
        have h1 := iteratedDeriv_comp_affine (5 / 4 : ℝ) (-1 / 8 : ℝ)
          (cd_iteratedDeriv (contDiff_extBoth f.2) r) 1 u
        simp only [iteratedDeriv_one, pow_one, ← iteratedDeriv_succ] at h1
        exact h1
      have hcv := intervalIntegral.integral_comp_mul_add
        (fun y => (iteratedDeriv (r + 1) (extBoth f.1) y) ^ 2)
        (by norm_num : (5 / 4 : ℝ) ≠ 0) (-1 / 8 : ℝ) (a := (0 : ℝ)) (b := 1)
      norm_num [smul_eq_mul] at hcv
      have hcv' : ∫ u in (0 : ℝ)..1,
          (iteratedDeriv (r + 1) (extBoth f.1) ((5 / 4 : ℝ) * u + (-1 / 8))) ^ 2 =
          (4 / 5 : ℝ) * ∫ y in (-1 / 8 : ℝ)..(9 / 8),
            (iteratedDeriv (r + 1) (extBoth f.1) y) ^ 2 := by
        simpa only [neg_div] using hcv
      calc ∫ u in (0 : ℝ)..1, (deriv v u) ^ 2
          = ∫ u in (0 : ℝ)..1, (25 / 16 : ℝ) *
              (iteratedDeriv (r + 1) (extBoth f.1) ((5 / 4 : ℝ) * u + (-1 / 8))) ^ 2 :=
            intervalIntegral.integral_congr fun u _ => by rw [hdv u]; ring
        _ = (25 / 16 : ℝ) * ∫ u in (0 : ℝ)..1,
              (iteratedDeriv (r + 1) (extBoth f.1) ((5 / 4 : ℝ) * u + (-1 / 8))) ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ = (5 / 4 : ℝ) * ∫ y in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv (r + 1) (extBoth f.1) y) ^ 2 := by rw [hcv']; ring
    have hnn0 : 0 ≤ ∫ y in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r (extBoth f.1) y) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hnn1 : 0 ≤ ∫ y in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv (r + 1) (extBoth f.1) y) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hle_sum : (∫ y in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r (extBoth f.1) y) ^ 2) +
        (∫ y in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv (r + 1) (extBoth f.1) y) ^ 2) ≤
        ∑ j : Fin (r + 2), ∫ y in (-1 / 8 : ℝ)..(9 / 8),
          (iteratedDeriv j.val (extBoth f.1) y) ^ 2 := by
      have hne : (⟨r, by omega⟩ : Fin (r + 2)) ≠ ⟨r + 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have hsub : ({(⟨r, by omega⟩ : Fin (r + 2)), ⟨r + 1, by omega⟩} : Finset (Fin (r + 2))) ⊆
          Finset.univ := Finset.subset_univ _
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun j : Fin (r + 2) =>
          ∫ y in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv j.val (extBoth f.1) y) ^ 2)
        (fun _ _ _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
      rw [Finset.sum_pair hne] at h2
      exact h2
    have hbound := hCe f.1 f.2
    rw [hI0, hI1] at hsup
    unfold normA
    nlinarith only [hsup, hnn0, hnn1, hle_sum, hbound, hCe_pos]
  · have hzero : iteratedDeriv r (extBoth f.1) t = 0 := by
      rcases lt_or_ge t (-1 / 8 : ℝ) with hlt | hge
      · have hev : extBoth f.1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
          filter_upwards [Iio_mem_nhds hlt] with y hy
          exact extBoth_eq_zero_outside _ (fun hm => not_lt.mpr (le_of_lt hy) hm.1)
        rw [hev.iteratedDeriv_eq r]; simp
      · have hgt : (9 / 8 : ℝ) < t := by by_contra hle; exact ht ⟨hge, not_lt.mp hle⟩
        have hev : extBoth f.1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          exact extBoth_eq_zero_outside _ (fun hm => not_lt.mpr (le_of_lt hy) hm.2)
        rw [hev.iteratedDeriv_eq r]; simp
    rw [hzero]; norm_num; exact mul_nonneg (by positivity) (normA_nonneg _ _)

private lemma sup_smoothZero_iteratedDeriv (r : ℕ) (g : SmoothZero) (t : ℝ) :
    (iteratedDeriv r g.1 t) ^ 2 ≤ 2 * normA (r + 1) g.1 := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have hsup := sup_le_sobolev1 (cd_iteratedDeriv g.2.1 r) (Ioo_subset_Icc_self ht)
    have hdv : ∀ u, deriv (iteratedDeriv r g.1) u = iteratedDeriv (r + 1) g.1 u := fun u => by
      rw [← iteratedDeriv_succ]
    simp_rw [hdv] at hsup
    have hne : (⟨r, by omega⟩ : Fin (r + 2)) ≠ ⟨r + 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({(⟨r, by omega⟩ : Fin (r + 2)),
        ⟨r + 1, by omega⟩} : Finset (Fin (r + 2))))
      (f := fun j : Fin (r + 2) => ∫ u in (0 : ℝ)..1, (iteratedDeriv j.val g.1 u) ^ 2)
      (fun _ _ _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
    rw [Finset.sum_pair hne] at h2
    change (iteratedDeriv r g.1 t) ^ 2 ≤ 2 *
      ∑ j : Fin (r + 2), ∫ u in (0 : ℝ)..1, (iteratedDeriv j.val g.1 u) ^ 2
    linarith
  · rw [iteratedDeriv_eq_zero_of_notMem_Ioo g.2.1 g.2.2 r ht]
    norm_num; exact normA_nonneg _ _

private lemma normA_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (f : ℝ → ℝ) :
    normA k₁ f ≤ normA k₂ f := by
  unfold normA
  let emb : Fin (k₁ + 1) ↪ Fin (k₂ + 1) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
  calc ∑ r : Fin (k₁ + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2
      = ∑ r ∈ Finset.univ.map emb, ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2 := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ r : Fin (k₂ + 1), ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val f x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _

private lemma abs_le_half_add_sq_div {a ε : ℝ} (hε : 0 < ε) :
    |a| ≤ (1 / 2 : ℝ) * (ε + a ^ 2 / ε) := by
  have h1 : 2 * ε * |a| ≤ ε ^ 2 + a ^ 2 := by
    have hsq := sq_nonneg (|a| - ε)
    rw [sub_sq, sq_abs] at hsq; linarith
  have h2 : |a| * (2 * ε) ≤ (ε + a ^ 2 / ε) * ε := by
    have hr : (ε + a ^ 2 / ε) * ε = ε ^ 2 + a ^ 2 := by field_simp [hε.ne']
    rw [hr]; linarith
  have h3 : (2 * |a|) * ε ≤ (ε + a ^ 2 / ε) * ε := by linarith
  have h4 := le_of_mul_le_mul_right h3 hε
  linarith

private noncomputable def step34InvOdd (s : RapidSeq) (x : ℝ) : ℝ :=
  ∑' m : ℤ, oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1 x

private noncomputable def step34InvEven (s : RapidSeq) (x : ℝ) : ℝ :=
  ∑' m : ℤ, evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1 x

private lemma contDiff_step34InvOdd (s : RapidSeq) :
    ContDiff ℝ (⊤ : ℕ∞) (step34InvOdd s) ∧
      ∀ r x, iteratedDeriv r (step34InvOdd s) x =
        ∑' m : ℤ, iteratedDeriv r
          (oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1) x := by
  have hbound : ∀ r : ℕ, ∃ M : ℤ → ℝ, Summable M ∧
      ∀ (m : ℤ) (x : ℝ),
        |iteratedDeriv r (oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1) x| ≤ M m := by
    intro r
    obtain ⟨Cs, hCs_pos, hCs⟩ := sup_extBoth_iteratedDeriv r
    obtain ⟨C1, hC1_pos, hC1⟩ := step1Fwd_bounds (r + 2)
    obtain ⟨_, _, CF, hCF_pos, hCF⟩ := fCoeff_rapid_and_equiv (r + 2)
    let K : ℝ := Cs * (8 : ℝ) ^ (2 * (r + 1)) * C1 * CF
    let M : ℤ → ℝ := fun m => (1 / 2 : ℝ) * (((1 : ℝ) / 2) ^ (zToNat m) +
      K * (((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 2)) * normS (r + 2) (rapidSlice s m).1))
    refine ⟨M, ?_, fun m x => ?_⟩
    · exact (summable_half_pow_zToNat.add
        ((rapidSlice_global_bound s (r + 2)).1.mul_left K)).mul_left _
    · let u_m := fSynthPer (rapidSlice s m)
      let f_m := (step1Fwd u_m).1
      have hsq_deriv : (iteratedDeriv r (oddExtTerm m f_m.1) x) ^ 2 ≤
          Cs * (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) *
            normA (r + 1) f_m.1 := by
        rw [iteratedDeriv_oddExtTerm m f_m.2 r x, mul_pow, mul_pow,
          inv_pow, Real.sq_sqrt (dyadLen_pos _).le, ← pow_mul, mul_comm r 2,
          ← mul_assoc, ← pow_succ']
        have hL_ge : (1 : ℝ) ≤ (dyadLen (2 * m + 1))⁻¹ := by
          rw [one_le_inv₀ (dyadLen_pos _)]; linarith [dyadLen_le_quarter (2 * m + 1)]
        have hL_pow : (dyadLen (2 * m + 1))⁻¹ ^ (2 * r + 1) ≤
            (dyadLen (2 * m + 1))⁻¹ ^ (2 * (r + 1)) :=
          pow_le_pow_right₀ hL_ge (by omega)
        have hL_ub : (dyadLen (2 * m + 1))⁻¹ ^ (2 * (r + 1)) ≤
            (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) := by
          calc (dyadLen (2 * m + 1))⁻¹ ^ (2 * (r + 1))
              ≤ (8 * (2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) :=
                pow_le_pow_left₀ (by positivity) (dyadLen_inv_bounds m).2.2.2 _
            _ = (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) := mul_pow _ _ _
        have hsup := hCs f_m ((x - dyadPt (2 * m + 1)) / dyadLen (2 * m + 1))
        calc (dyadLen (2 * m + 1))⁻¹ ^ (2 * r + 1) *
              (iteratedDeriv r (extBoth f_m.1) _) ^ 2
            ≤ ((8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1))) *
              (Cs * normA (r + 1) f_m.1) :=
              mul_le_mul (hL_pow.trans hL_ub) hsup (sq_nonneg _) (by positivity)
          _ = Cs * (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) *
              normA (r + 1) f_m.1 := by ring
      have hnorm_fm : normA (r + 1) f_m.1 ≤ C1 * CF * normS (r + 2) (rapidSlice s m).1 := by
        have h1 : normA (r + 1) f_m.1 ≤ normA (r + 2) f_m.1 := normA_mono (by omega) _
        have h2 : normA (r + 2) f_m.1 ≤ C1 * normC (r + 2) u_m.1 := by
          have := hC1 u_m
          linarith [normA_nonneg (r + 2) (step1Fwd u_m).2.1]
        have h3 : normC (r + 2) u_m.1 ≤ CF * normS (r + 2) (rapidSlice s m).1 := by
          have := (hCF u_m).2.2
          have hfc : fCoeff u_m.1 = (rapidSlice s m).1 := funext (fCoeff_fSynth (rapidSlice s m))
          rwa [hfc] at this
        calc normA (r + 1) f_m.1 ≤ normA (r + 2) f_m.1 := h1
          _ ≤ C1 * normC (r + 2) u_m.1 := h2
          _ ≤ C1 * (CF * normS (r + 2) (rapidSlice s m).1) :=
              mul_le_mul_of_nonneg_left h3 hC1_pos.le
          _ = C1 * CF * normS (r + 2) (rapidSlice s m).1 := by ring
      let ε : ℝ := ((1 : ℝ) / 2) ^ (zToNat m)
      have hε_pos : 0 < ε := by positivity
      have hinv_ε : ε⁻¹ = (2 : ℝ) ^ (zToNat m) := by
        simp only [ε, one_div, inv_pow, inv_inv]
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (zToNat m) := one_le_pow₀ (by norm_num)
      have hpow_up : (2 : ℝ) ^ (zToNat m) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) ≤
          ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 2)) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ h2ge (by omega)
      calc |iteratedDeriv r (oddExtTerm m f_m.1) x|
          ≤ (1 / 2 : ℝ) * (ε + (iteratedDeriv r (oddExtTerm m f_m.1) x) ^ 2 / ε) :=
            abs_le_half_add_sq_div hε_pos
        _ = (1 / 2 : ℝ) * (ε +
          (2 : ℝ) ^ (zToNat m) * (iteratedDeriv r (oddExtTerm m f_m.1) x) ^ 2) := by
            rw [div_eq_mul_inv ((iteratedDeriv r (oddExtTerm m f_m.1) x) ^ 2) ε,
              hinv_ε, mul_comm _ ((2 : ℝ) ^ (zToNat m))]
        _ ≤ (1 / 2 : ℝ) * (ε + (2 : ℝ) ^ (zToNat m) *
              (Cs * (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) *
                (C1 * CF * normS (r + 2) (rapidSlice s m).1))) := by
            gcongr
            exact hsq_deriv.trans (mul_le_mul_of_nonneg_left hnorm_fm (by positivity))
        _ = (1 / 2 : ℝ) * (ε + K *
              (((2 : ℝ) ^ (zToNat m) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1))) *
                normS (r + 2) (rapidSlice s m).1)) := by
            simp only [K]; ring
        _ ≤ M m := by
            simp only [M, ε]
            have hK_nn : 0 ≤ K := by positivity
            exact mul_le_mul_of_nonneg_left
              (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_up (normS_nonneg _ _)) hK_nn))
              (by norm_num)
  choose M hM_sum hM_bd using hbound
  exact contDiff_tsum_real
    (fun m => oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1)
    (fun m => contDiff_oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.2)
    M hM_sum hM_bd

private lemma contDiff_step34InvEven (s : RapidSeq) :
    ContDiff ℝ (⊤ : ℕ∞) (step34InvEven s) ∧
      ∀ r x, iteratedDeriv r (step34InvEven s) x =
        ∑' m : ℤ, iteratedDeriv r
          (evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1) x := by
  have hbound : ∀ r : ℕ, ∃ M : ℤ → ℝ, Summable M ∧
      ∀ (m : ℤ) (x : ℝ),
        |iteratedDeriv r (evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1) x| ≤ M m := by
    intro r
    obtain ⟨C1, hC1_pos, hC1⟩ := step1Fwd_bounds (r + 2)
    obtain ⟨_, _, CF, hCF_pos, hCF⟩ := fCoeff_rapid_and_equiv (r + 2)
    let K : ℝ := 2 * (8 : ℝ) ^ (2 * (r + 1)) * C1 * CF
    let M : ℤ → ℝ := fun m => (1 / 2 : ℝ) * (((1 : ℝ) / 2) ^ (zToNat m) +
      K * (((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 2)) * normS (r + 2) (rapidSlice s m).1))
    refine ⟨M, ?_, fun m x => ?_⟩
    · exact (summable_half_pow_zToNat.add
        ((rapidSlice_global_bound s (r + 2)).1.mul_left K)).mul_left _
    · let u_m := fSynthPer (rapidSlice s m)
      let g_m := (step1Fwd u_m).2
      have hsq_deriv : (iteratedDeriv r (evenTerm m g_m.1) x) ^ 2 ≤
          2 * (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) *
            normA (r + 1) g_m.1 := by
        rw [iteratedDeriv_evenTerm m g_m.2.1 r x, mul_pow, mul_pow,
          inv_pow, Real.sq_sqrt (dyadLen_pos _).le, ← pow_mul, mul_comm r 2,
          ← mul_assoc, ← pow_succ']
        have hL_ge : (1 : ℝ) ≤ (dyadLen (2 * m))⁻¹ := by
          rw [one_le_inv₀ (dyadLen_pos _)]; linarith [dyadLen_le_quarter (2 * m)]
        have hL_pow : (dyadLen (2 * m))⁻¹ ^ (2 * r + 1) ≤ (dyadLen (2 * m))⁻¹ ^ (2 * (r + 1)) :=
          pow_le_pow_right₀ hL_ge (by omega)
        have hL_ub : (dyadLen (2 * m))⁻¹ ^ (2 * (r + 1)) ≤
            (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) := by
          calc (dyadLen (2 * m))⁻¹ ^ (2 * (r + 1))
              ≤ (8 * (2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) :=
                pow_le_pow_left₀ (by positivity) (dyadLen_inv_bounds m).2.1 _
            _ = (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) := mul_pow _ _ _
        have hsup := sup_smoothZero_iteratedDeriv r g_m ((x - dyadPt (2 * m)) / dyadLen (2 * m))
        calc (dyadLen (2 * m))⁻¹ ^ (2 * r + 1) * (iteratedDeriv r g_m.1 _) ^ 2
            ≤ ((8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1))) *
              (2 * normA (r + 1) g_m.1) :=
              mul_le_mul (hL_pow.trans hL_ub) hsup (sq_nonneg _) (by positivity)
          _ = 2 * (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) *
              normA (r + 1) g_m.1 := by ring
      have hnorm_gm : normA (r + 1) g_m.1 ≤ C1 * CF * normS (r + 2) (rapidSlice s m).1 := by
        have h1 : normA (r + 1) g_m.1 ≤ normA (r + 2) g_m.1 := normA_mono (by omega) _
        have h2 : normA (r + 2) g_m.1 ≤ C1 * normC (r + 2) u_m.1 := by
          have := hC1 u_m
          linarith [normA_nonneg (r + 2) (step1Fwd u_m).1.1]
        have h3 : normC (r + 2) u_m.1 ≤ CF * normS (r + 2) (rapidSlice s m).1 := by
          have := (hCF u_m).2.2
          have hfc : fCoeff u_m.1 = (rapidSlice s m).1 := funext (fCoeff_fSynth (rapidSlice s m))
          rwa [hfc] at this
        calc normA (r + 1) g_m.1 ≤ normA (r + 2) g_m.1 := h1
          _ ≤ C1 * normC (r + 2) u_m.1 := h2
          _ ≤ C1 * (CF * normS (r + 2) (rapidSlice s m).1) :=
              mul_le_mul_of_nonneg_left h3 hC1_pos.le
          _ = C1 * CF * normS (r + 2) (rapidSlice s m).1 := by ring
      let ε : ℝ := ((1 : ℝ) / 2) ^ (zToNat m)
      have hε_pos : 0 < ε := by positivity
      have hinv_ε : ε⁻¹ = (2 : ℝ) ^ (zToNat m) := by
        simp only [ε, one_div, inv_pow, inv_inv]
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (zToNat m) := one_le_pow₀ (by norm_num)
      have hpow_up : (2 : ℝ) ^ (zToNat m) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) ≤
          ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 2)) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ h2ge (by omega)
      calc |iteratedDeriv r (evenTerm m g_m.1) x|
          ≤ (1 / 2 : ℝ) * (ε + (iteratedDeriv r (evenTerm m g_m.1) x) ^ 2 / ε) :=
            abs_le_half_add_sq_div hε_pos
        _ = (1 / 2 : ℝ) * (ε +
          (2 : ℝ) ^ (zToNat m) * (iteratedDeriv r (evenTerm m g_m.1) x) ^ 2) := by
            rw [div_eq_mul_inv ((iteratedDeriv r (evenTerm m g_m.1) x) ^ 2) ε,
              hinv_ε, mul_comm _ ((2 : ℝ) ^ (zToNat m))]
        _ ≤ (1 / 2 : ℝ) * (ε + (2 : ℝ) ^ (zToNat m) *
              (2 * (8 : ℝ) ^ (2 * (r + 1)) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1)) *
                (C1 * CF * normS (r + 2) (rapidSlice s m).1))) := by
            gcongr
            exact hsq_deriv.trans (mul_le_mul_of_nonneg_left hnorm_gm (by positivity))
        _ = (1 / 2 : ℝ) * (ε + K *
              (((2 : ℝ) ^ (zToNat m) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * (r + 1))) *
                normS (r + 2) (rapidSlice s m).1)) := by
            simp only [K]; ring
        _ ≤ M m := by
            simp only [M, ε]
            have hK_nn : 0 ≤ K := by positivity
            exact mul_le_mul_of_nonneg_left
              (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_up (normS_nonneg _ _)) hK_nn))
              (by norm_num)
  choose M hM_sum hM_bd using hbound
  exact contDiff_tsum_real
    (fun m => evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1)
    (fun m => contDiff_evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.2.1)
    M hM_sum hM_bd

private noncomputable def step34Inv (s : RapidSeq) : SmoothZero :=
  ⟨fun x => step34InvOdd s x + step34InvEven s x,
    (contDiff_step34InvOdd s).1.add (contDiff_step34InvEven s).1,
    fun x hx => by
      have h1 : step34InvOdd s x = 0 := by
        unfold step34InvOdd
        have h0 : (fun m : ℤ =>
            oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1 x) = fun _ => (0 : ℝ) := by
          ext m
          exact oddExtTerm_eq_zero_of_notMem_mid m _ fun hm =>
            hx ⟨lt_trans (midEven_mem_Ioo m).1 hm.1, lt_trans hm.2 (midEven_mem_Ioo (m + 1)).2⟩
        rw [h0, tsum_zero]
      have h2 : step34InvEven s x = 0 := by
        unfold step34InvEven
        have h0 : (fun m : ℤ =>
            evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1 x) = fun _ => (0 : ℝ) := by
          ext m
          exact evenTerm_eq_zero_of_notMem m _ fun hm =>
            hx ⟨lt_trans (dyadPt_mem_Ioo (2 * m)).1 hm.1,
                lt_trans hm.2 (dyadPt_mem_Ioo (2 * m + 1)).2⟩
        rw [h0, tsum_zero]
      dsimp only; rw [h1, h2, add_zero]⟩

/-- Pairwise disjointness helper: if at most one `m : ℤ` has `a m ≠ 0`, then
`(∑' m, a m)^2` is the limit of `∑ m ∈ Icc (-N) N, (a m)^2`, dominated by `(∑' m, a m)^2`. -/
private lemma disjoint_tsum_sq_partial {a : ℤ → ℝ}
    (hdisj : ∀ m₁ m₂ : ℤ, m₁ ≠ m₂ → a m₁ = 0 ∨ a m₂ = 0) :
    (∀ N : ℕ, ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), (a m) ^ 2 ≤ (∑' m : ℤ, a m) ^ 2) ∧
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), (a m) ^ 2)
      atTop (𝓝 ((∑' m : ℤ, a m) ^ 2)) := by
  by_cases hex : ∃ m₀ : ℤ, a m₀ ≠ 0
  · obtain ⟨m₀, hm₀⟩ := hex
    have hzero : ∀ m : ℤ, m ≠ m₀ → a m = 0 := fun m hne =>
      (hdisj m m₀ hne).resolve_right hm₀
    have htsum : (∑' m : ℤ, a m) = a m₀ := tsum_eq_single m₀ hzero
    rw [htsum]
    constructor
    · intro N
      by_cases hmem : m₀ ∈ Finset.Icc (- (N : ℤ)) (N : ℤ)
      · rw [Finset.sum_eq_single m₀ (fun m _ hne => by rw [hzero m hne]; norm_num)
          (fun h => absurd hmem h)]
      · rw [Finset.sum_eq_zero (fun m hm => by
          have hne : m ≠ m₀ := fun heq => hmem (heq ▸ hm)
          rw [hzero m hne]; norm_num)]
        exact sq_nonneg _
    · refine tendsto_atTop_of_eventually_const (i₀ := m₀.natAbs) fun N hN => ?_
      have hmem : m₀ ∈ Finset.Icc (- (N : ℤ)) (N : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact Finset.sum_eq_single m₀ (fun m _ hne => by rw [hzero m hne]; norm_num)
        (fun h => absurd hmem h)
  · push Not at hex
    have htsum : (∑' m : ℤ, a m) = 0 := by
      have : a = fun _ => (0 : ℝ) := funext hex
      rw [this, tsum_zero]
    rw [htsum]
    have hsum0 : ∀ N : ℕ, ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), (a m) ^ 2 = 0 := fun N =>
      Finset.sum_eq_zero fun m _ => by rw [hex m]; norm_num
    simp_rw [hsum0]
    exact ⟨fun _ => by norm_num, by rw [zero_pow (by norm_num)]; exact tendsto_const_nhds⟩

private lemma step34Inv_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ s : RapidSeq, normA k (step34Inv s).1 ≤ C * normS k s.1 := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := extBoth_sobolev_bound k
  obtain ⟨C1, hC1_pos, hC1⟩ := step1Fwd_bounds k
  obtain ⟨_, _, CF, hCF_pos, hCF⟩ := fCoeff_rapid_and_equiv k
  let C_odd : ℝ := Ce * (8 : ℝ) ^ (2 * k) * C1 * CF
  let C_even : ℝ := (8 : ℝ) ^ (2 * k) * C1 * CF
  refine ⟨2 * (C_odd + C_even), by positivity, fun s => ?_⟩
  have hcd_odd := contDiff_step34InvOdd s
  have hcd_even := contDiff_step34InvEven s
  have hadd := normA_add_le k hcd_odd.1 hcd_even.1
  -- Bound normA k (step34InvOdd s) via DCT
  have hodd_bd : normA k (step34InvOdd s) ≤ C_odd * normS k s.1 := by
    let h_m : ℤ → ℝ → ℝ := fun m => oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1
    have hdisj : ∀ (r : ℕ) (x : ℝ) (m₁ m₂ : ℤ), m₁ ≠ m₂ →
        iteratedDeriv r (h_m m₁) x = 0 ∨ iteratedDeriv r (h_m m₂) x = 0 := by
      intro r x m₁ m₂ hne
      by_cases hx1 : x ∈ Ioo (midEven m₁) (midEven (m₁ + 1))
      · right
        refine iteratedDeriv_oddExtTerm_eq_zero_of_notMem_mid m₂ _ r fun hx2 => ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := midEven_strictMono.monotone (by omega : m₁ + 1 ≤ m₂)
          linarith [hx1.2, hx2.1]
        · have := midEven_strictMono.monotone (by omega : m₂ + 1 ≤ m₁)
          linarith [hx2.2, hx1.1]
      · left; exact iteratedDeriv_oddExtTerm_eq_zero_of_notMem_mid m₁ _ r hx1
    have htend : ∀ r : Fin (k + 1),
        Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
          ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2)
          atTop (𝓝 (∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (step34InvOdd s) x) ^ 2)) := by
      intro r
      have heq_N : ∀ N : ℕ,
          (∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
            ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2) =
          ∫ x in Ioc (0 : ℝ) 1,
            ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), (iteratedDeriv r.val (h_m m) x) ^ 2 := by
        intro N
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_finsetSum]
        intro m _
        exact ((cont_iteratedDeriv (contDiff_oddExtTerm m
          (step1Fwd (fSynthPer (rapidSlice s m))).1.2) r.val).pow 2).intervalIntegrable 0 1
      simp_rw [heq_N, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine tendsto_integral_of_dominated_convergence
        (fun x => (iteratedDeriv r.val (step34InvOdd s) x) ^ 2) ?_ ?_ ?_ ?_
      · intro N
        exact (continuous_finsetSum _ fun m _ =>
          (cont_iteratedDeriv (contDiff_oddExtTerm m
            (step1Fwd (fSynthPer (rapidSlice s m))).1.2) r.val).pow 2).aestronglyMeasurable
      · exact ((cont_iteratedDeriv hcd_odd.1 r.val).pow 2).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      · intro N
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          hcd_odd.2 r.val x]
        exact (disjoint_tsum_sq_partial (hdisj r.val x)).1 N
      · filter_upwards with x
        rw [hcd_odd.2 r.val x]
        exact (disjoint_tsum_sq_partial (hdisj r.val x)).2
    have htend_sum : Tendsto (fun N : ℕ =>
        ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), normA k (h_m m))
        atTop (𝓝 (normA k (step34InvOdd s))) := by
      have hswap : ∀ N : ℕ, (∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), normA k (h_m m)) =
          ∑ r : Fin (k + 1), ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
            ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2 := fun N => by
        unfold normA; rw [Finset.sum_comm]
      simp_rw [hswap]
      exact tendsto_finsetSum _ fun r _ => htend r
    -- Bound each normA k (h_m m)
    have hm_bd : ∀ m : ℤ,
        normA k (h_m m) ≤
          C_odd * (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1) := by
      intro m
      let u_m := fSynthPer (rapidSlice s m)
      let f_m := (step1Fwd u_m).1
      have hL := dyadLen_pos (2 * m + 1)
      have hr_int : ∀ r : Fin (k + 1),
          ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2 ≤
            (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
              ∫ u in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f_m.1) u) ^ 2 := by
        intro r
        have hlo : (0 : ℝ) < dyadPt (2 * m + 1) - dyadLen (2 * m + 1) / 8 :=
          lt_trans (midEven_mem_Ioo m).1 (midEven_bounds m).2.1
        have hhi : dyadPt (2 * m + 2) + dyadLen (2 * m + 1) / 8 < 1 :=
          lt_trans (midEven_bounds m).2.2 (midEven_mem_Ioo (m + 1)).2
        have hzero_outside : ∀ x ∉ Ioo (dyadPt (2 * m + 1) - dyadLen (2 * m + 1) / 8)
            (dyadPt (2 * m + 2) + dyadLen (2 * m + 1) / 8),
            (iteratedDeriv r.val (h_m m) x) ^ 2 = 0 := by
          intro x hx
          have : iteratedDeriv r.val (h_m m) x = 0 := by
            rw [iteratedDeriv_oddExtTerm m f_m.2 r.val x]
            have hp : dyadPt (2 * m + 2) = dyadPt (2 * m + 1) + dyadLen (2 * m + 1) := by
              unfold dyadLen; ring
            set t := (x - dyadPt (2 * m + 1)) / dyadLen (2 * m + 1)
            have hnot : t ∉ Ioo (-1 / 8 : ℝ) (9 / 8) := by
              intro hm
              exact hx ⟨by linarith [(lt_div_iff₀ hL).mp hm.1],
                by linarith [(div_lt_iff₀ hL).mp hm.2]⟩
            rcases le_or_gt t (-1 / 8 : ℝ) with h1 | h1
            · rcases lt_or_eq_of_le h1 with hlt | heq
              · have hev : extBoth f_m.1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
                  filter_upwards [Iio_mem_nhds hlt] with y hy
                  exact extBoth_eq_zero_outside _ (fun hm => not_lt.mpr (le_of_lt hy) hm.1)
                rw [hev.iteratedDeriv_eq r.val]; simp
              · rw [heq, eq_zero_of_zero_lt (cont_iteratedDeriv (contDiff_extBoth f_m.2) r.val) _
                  (fun y hy => by
                    have hev : extBoth f_m.1 =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
                      filter_upwards [Iio_mem_nhds hy] with z hz
                      exact extBoth_eq_zero_outside _ (fun hm => not_lt.mpr (le_of_lt hz) hm.1)
                    rw [hev.iteratedDeriv_eq r.val]; simp)]; simp
            · have hge : (9 / 8 : ℝ) ≤ t := by
                by_contra hlt; exact hnot ⟨h1, not_le.mp hlt⟩
              rcases lt_or_eq_of_le hge with hgt | heq
              · have hev : extBoth f_m.1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
                  filter_upwards [Ioi_mem_nhds hgt] with y hy
                  exact extBoth_eq_zero_outside _ (fun hm => not_lt.mpr (le_of_lt hy) hm.2)
                rw [hev.iteratedDeriv_eq r.val]; simp
              · rw [← heq, eq_zero_of_zero_gt (cont_iteratedDeriv (contDiff_extBoth f_m.2) r.val) _
                  (fun y hy => by
                    have hev : extBoth f_m.1 =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
                      filter_upwards [Ioi_mem_nhds hy] with z hz
                      exact extBoth_eq_zero_outside _ (fun hm => not_lt.mpr (le_of_lt hz) hm.2)
                    rw [hev.iteratedDeriv_eq r.val]; simp)]; simp
          rw [this]; norm_num
        -- Shrink integral from [0, 1] to [p - L/8, p + 9L/8]
        set a0 := dyadPt (2 * m + 1) - dyadLen (2 * m + 1) / 8
        set b0 := dyadPt (2 * m + 2) + dyadLen (2 * m + 1) / 8
        have hab : a0 ≤ b0 := by
          have hp : dyadPt (2 * m + 2) = dyadPt (2 * m + 1) + dyadLen (2 * m + 1) := by
            unfold dyadLen; ring
          dsimp only [a0, b0]; linarith
        have hshrink : ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2 =
            ∫ x in a0..b0, (iteratedDeriv r.val (h_m m) x) ^ 2 := by
          have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun x => (iteratedDeriv r.val (h_m m) x) ^ 2) (a := (0 : ℝ)) (b := a0) (c := b0)
            ((cont_iteratedDeriv
              (contDiff_oddExtTerm m f_m.2) r.val).pow 2 |>.intervalIntegrable _ _)
            ((cont_iteratedDeriv
              (contDiff_oddExtTerm m f_m.2) r.val).pow 2 |>.intervalIntegrable _ _)).symm
          have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun x => (iteratedDeriv r.val (h_m m) x) ^ 2) (a := (0 : ℝ)) (b := b0)
              (c := (1 : ℝ))
            ((cont_iteratedDeriv
              (contDiff_oddExtTerm m f_m.2) r.val).pow 2 |>.intervalIntegrable _ _)
            ((cont_iteratedDeriv
              (contDiff_oddExtTerm m f_m.2) r.val).pow 2 |>.intervalIntegrable _ _)).symm
          have hz1 : ∫ x in (0 : ℝ)..a0, (iteratedDeriv r.val (h_m m) x) ^ 2 = 0 := by
            rw [intervalIntegral.integral_of_le hlo.le,
              setIntegral_congr_fun measurableSet_Ioc (fun x hx =>
                hzero_outside x fun hm => not_lt.mpr hx.2 hm.1), integral_zero]
          have hz2 : ∫ x in b0..(1 : ℝ), (iteratedDeriv r.val (h_m m) x) ^ 2 = 0 := by
            rw [intervalIntegral.integral_of_le hhi.le,
              setIntegral_congr_fun measurableSet_Ioc (fun x hx =>
                hzero_outside x fun hm => not_lt.mpr hx.1.le hm.2), integral_zero]
          rw [h2, h1, hz1, hz2, zero_add, add_zero]
        rw [hshrink]
        have hcv := intervalIntegral.integral_comp_mul_add
          (fun u => (iteratedDeriv r.val (extBoth f_m.1) u) ^ 2)
          (inv_ne_zero hL.ne') (- dyadPt (2 * m + 1) / dyadLen (2 * m + 1)) (a := a0) (b := b0)
        have ha_eq : (dyadLen (2 * m + 1))⁻¹ * a0 + (- dyadPt (2 * m + 1) / dyadLen (2 * m + 1)) =
            (-1 / 8 : ℝ) := by simp only [a0]; field_simp [hL.ne']; ring
        have hb_eq : (dyadLen (2 * m + 1))⁻¹ * b0 + (- dyadPt (2 * m + 1) / dyadLen (2 * m + 1)) =
            (9 / 8 : ℝ) := by
          have hp : dyadPt (2 * m + 2) = dyadPt (2 * m + 1) + dyadLen (2 * m + 1) := by
            unfold dyadLen; ring
          simp only [b0, hp]; field_simp [hL.ne']; ring
        rw [ha_eq, hb_eq, inv_inv, smul_eq_mul] at hcv
        have hint_eq : ∫ x in a0..b0, (iteratedDeriv r.val (h_m m) x) ^ 2 =
            (dyadLen (2 * m + 1))⁻¹ ^ (2 * r.val) *
              ∫ u in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f_m.1) u) ^ 2 := by
          calc ∫ x in a0..b0, (iteratedDeriv r.val (h_m m) x) ^ 2
              = ∫ x in a0..b0, ((dyadLen (2 * m + 1))⁻¹ ^ (2 * r.val + 1)) *
                  (iteratedDeriv r.val (extBoth f_m.1)
                    ((dyadLen (2 * m + 1))⁻¹ * x + (- dyadPt (2 * m + 1) / dyadLen (2 * m +
                      1)))) ^ 2 :=
                intervalIntegral.integral_congr fun x _ => by
                  rw [iteratedDeriv_oddExtTerm m f_m.2 r.val x, mul_pow, mul_pow, inv_pow,
                    Real.sq_sqrt hL.le, ← pow_mul, mul_comm r.val 2, ← mul_assoc, ← pow_succ']
                  congr 3; ring
            _ = (dyadLen (2 * m + 1))⁻¹ ^ (2 * r.val + 1) *
                (dyadLen (2 * m + 1) * ∫ u in (-1 / 8 : ℝ)..(9 / 8),
                  (iteratedDeriv r.val (extBoth f_m.1) u) ^ 2) := by
                rw [intervalIntegral.integral_const_mul, hcv]
            _ = (dyadLen (2 * m + 1))⁻¹ ^ (2 * r.val) *
                ∫ u in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f_m.1) u) ^ 2 := by
                rw [pow_succ (dyadLen (2 * m + 1))⁻¹ (2 * r.val),
                  mul_assoc ((dyadLen (2 * m + 1))⁻¹ ^ (2 * r.val)),
                  ← mul_assoc (dyadLen (2 * m + 1))⁻¹, inv_mul_cancel₀ hL.ne', one_mul]
        rw [hint_eq]
        have hL_ge : (1 : ℝ) ≤ (dyadLen (2 * m + 1))⁻¹ := by
          rw [one_le_inv₀ hL]; linarith [dyadLen_le_quarter (2 * m + 1)]
        have hpow_le : (dyadLen (2 * m + 1))⁻¹ ^ (2 * r.val) ≤
            (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) := by
          calc (dyadLen (2 * m + 1))⁻¹ ^ (2 * r.val)
              ≤ (dyadLen (2 * m + 1))⁻¹ ^ (2 * k) :=
                pow_le_pow_right₀ hL_ge (by have := r.isLt; omega)
            _ ≤ (8 * (2 : ℝ) ^ (zToNat m)) ^ (2 * k) :=
                pow_le_pow_left₀ (by positivity) (dyadLen_inv_bounds m).2.2.2 _
            _ = (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) := mul_pow _ _ _
        exact mul_le_mul_of_nonneg_right hpow_le
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
      have hfc : fCoeff u_m.1 = (rapidSlice s m).1 := funext (fCoeff_fSynth (rapidSlice s m))
      have hfm_bd : normA k f_m.1 ≤ C1 * CF * normS k (rapidSlice s m).1 := by
        have h1 : normA k f_m.1 ≤ C1 * normC k u_m.1 := by
          have := hC1 u_m; linarith [normA_nonneg k (step1Fwd u_m).2.1]
        have h2 : normC k u_m.1 ≤ CF * normS k (rapidSlice s m).1 := by
          have := (hCF u_m).2.2; rwa [hfc] at this
        calc normA k f_m.1 ≤ C1 * normC k u_m.1 := h1
          _ ≤ C1 * (CF * normS k (rapidSlice s m).1) := mul_le_mul_of_nonneg_left h2 hC1_pos.le
          _ = C1 * CF * normS k (rapidSlice s m).1 := by ring
      calc normA k (h_m m)
          ≤ ∑ r : Fin (k + 1), (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
              ∫ u in (-1 / 8 : ℝ)..(9 / 8), (iteratedDeriv r.val (extBoth f_m.1) u) ^ 2 :=
            Finset.sum_le_sum fun r _ => hr_int r
        _ = (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
            ∑ r : Fin (k + 1), ∫ u in (-1 / 8 : ℝ)..(9 / 8),
              (iteratedDeriv r.val (extBoth f_m.1) u) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * (Ce * normA k f_m.1) :=
            mul_le_mul_of_nonneg_left (hCe f_m.1 f_m.2) (by positivity)
        _ ≤ (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
              (Ce * (C1 * CF * normS k (rapidSlice s m).1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfm_bd hCe_pos.le) (by positivity)
        _ = C_odd * (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1) := by
            simp only [C_odd]; ring
    refine le_of_tendsto htend_sum (Eventually.of_forall fun N => ?_)
    have hgb := rapidSlice_global_bound s k
    calc ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), normA k (h_m m)
        ≤ ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
            C_odd * (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1) :=
          Finset.sum_le_sum fun m _ => hm_bd m
      _ = C_odd * ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
            ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_odd * ∑' m : ℤ, ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1 :=
          mul_le_mul_of_nonneg_left
            (hgb.1.sum_le_tsum _ (fun m _ => mul_nonneg (by positivity) (normS_nonneg _ _)))
            (by positivity)
      _ ≤ C_odd * normS k s.1 := mul_le_mul_of_nonneg_left hgb.2 (by positivity)
  -- Bound normA k (step34InvEven s) via DCT
  have heven_bd : normA k (step34InvEven s) ≤ C_even * normS k s.1 := by
    let h_m : ℤ → ℝ → ℝ := fun m => evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1
    have hdisj : ∀ (r : ℕ) (x : ℝ) (m₁ m₂ : ℤ), m₁ ≠ m₂ →
        iteratedDeriv r (h_m m₁) x = 0 ∨ iteratedDeriv r (h_m m₂) x = 0 := by
      intro r x m₁ m₂ hne
      by_cases hx1 : x ∈ Ioo (dyadPt (2 * m₁)) (dyadPt (2 * m₁ + 1))
      · right
        refine iteratedDeriv_evenTerm_eq_zero_of_notMem m₂ _ r fun hx2 => ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := dyadPt_strictMono.monotone (by omega : 2 * m₁ + 1 ≤ 2 * m₂)
          linarith [hx1.2, hx2.1]
        · have := dyadPt_strictMono.monotone (by omega : 2 * m₂ + 1 ≤ 2 * m₁)
          linarith [hx2.2, hx1.1]
      · left; exact iteratedDeriv_evenTerm_eq_zero_of_notMem m₁ _ r hx1
    have htend : ∀ r : Fin (k + 1),
        Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
          ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2)
          atTop (𝓝 (∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (step34InvEven s) x) ^ 2)) := by
      intro r
      have heq_N : ∀ N : ℕ,
          (∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
            ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2) =
          ∫ x in Ioc (0 : ℝ) 1,
            ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), (iteratedDeriv r.val (h_m m) x) ^ 2 := by
        intro N
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_finsetSum]
        intro m _
        exact ((cont_iteratedDeriv (contDiff_evenTerm m
          (step1Fwd (fSynthPer (rapidSlice s m))).2.2.1) r.val).pow 2).intervalIntegrable 0 1
      simp_rw [heq_N, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine tendsto_integral_of_dominated_convergence
        (fun x => (iteratedDeriv r.val (step34InvEven s) x) ^ 2) ?_ ?_ ?_ ?_
      · intro N
        exact (continuous_finsetSum _ fun m _ =>
          (cont_iteratedDeriv (contDiff_evenTerm m
            (step1Fwd (fSynthPer (rapidSlice s m))).2.2.1) r.val).pow 2).aestronglyMeasurable
      · exact ((cont_iteratedDeriv hcd_even.1 r.val).pow 2).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      · intro N
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          hcd_even.2 r.val x]
        exact (disjoint_tsum_sq_partial (hdisj r.val x)).1 N
      · filter_upwards with x
        rw [hcd_even.2 r.val x]
        exact (disjoint_tsum_sq_partial (hdisj r.val x)).2
    have htend_sum : Tendsto (fun N : ℕ =>
        ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), normA k (h_m m))
        atTop (𝓝 (normA k (step34InvEven s))) := by
      have hswap : ∀ N : ℕ, (∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), normA k (h_m m)) =
          ∑ r : Fin (k + 1), ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
            ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2 := fun N => by
        unfold normA; rw [Finset.sum_comm]
      simp_rw [hswap]
      exact tendsto_finsetSum _ fun r _ => htend r
    have hm_bd : ∀ m : ℤ,
        normA k (h_m m) ≤
          C_even * (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1) := by
      intro m
      let u_m := fSynthPer (rapidSlice s m)
      let g_m := (step1Fwd u_m).2
      have hL := dyadLen_pos (2 * m)
      have hr_int : ∀ r : Fin (k + 1),
          ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2 ≤
            (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
              ∫ u in (0 : ℝ)..1, (iteratedDeriv r.val g_m.1 u) ^ 2 := by
        intro r
        set a0 := dyadPt (2 * m)
        set b0 := dyadPt (2 * m + 1)
        have hlo : (0 : ℝ) < a0 := (dyadPt_mem_Ioo (2 * m)).1
        have hhi : b0 < 1 := (dyadPt_mem_Ioo (2 * m + 1)).2
        have hshrink : ∫ x in (0 : ℝ)..1, (iteratedDeriv r.val (h_m m) x) ^ 2 =
            ∫ x in a0..b0, (iteratedDeriv r.val (h_m m) x) ^ 2 := by
          have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun x => (iteratedDeriv r.val (h_m m) x) ^ 2) (a := (0 : ℝ)) (b := a0) (c := b0)
            ((cont_iteratedDeriv
              (contDiff_evenTerm m g_m.2.1) r.val).pow 2 |>.intervalIntegrable _ _)
            ((cont_iteratedDeriv
              (contDiff_evenTerm m g_m.2.1) r.val).pow 2 |>.intervalIntegrable _ _)).symm
          have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun x => (iteratedDeriv r.val (h_m m) x) ^ 2) (a := (0 : ℝ)) (b := b0)
              (c := (1 : ℝ))
            ((cont_iteratedDeriv
              (contDiff_evenTerm m g_m.2.1) r.val).pow 2 |>.intervalIntegrable _ _)
            ((cont_iteratedDeriv
              (contDiff_evenTerm m g_m.2.1) r.val).pow 2 |>.intervalIntegrable _ _)).symm
          have hz1 : ∫ x in (0 : ℝ)..a0, (iteratedDeriv r.val (h_m m) x) ^ 2 = 0 := by
            rw [intervalIntegral.integral_of_le hlo.le,
              setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) (fun x hx => by
                rw [iteratedDeriv_evenTerm_eq_zero_of_notMem m g_m r.val
                  (fun hm => not_lt.mpr hx.2 hm.1)]; norm_num), integral_zero]
          have hz2 : ∫ x in b0..(1 : ℝ), (iteratedDeriv r.val (h_m m) x) ^ 2 = 0 := by
            rw [intervalIntegral.integral_of_le hhi.le,
              setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) (fun x hx => by
                rw [iteratedDeriv_evenTerm_eq_zero_of_notMem m g_m r.val
                  (fun hm => not_lt.mpr hx.1.le hm.2)]; norm_num), integral_zero]
          rw [h2, h1, hz1, hz2, zero_add, add_zero]
        rw [hshrink]
        have hcv := intervalIntegral.integral_comp_mul_add
          (fun u => (iteratedDeriv r.val g_m.1 u) ^ 2)
          (inv_ne_zero hL.ne') (- a0 / dyadLen (2 * m)) (a := a0) (b := b0)
        have ha_eq : (dyadLen (2 * m))⁻¹ * a0 + (- a0 / dyadLen (2 * m)) = (0 : ℝ) := by
          field_simp [hL.ne']; ring
        have hb_eq : (dyadLen (2 * m))⁻¹ * b0 + (- a0 / dyadLen (2 * m)) = (1 : ℝ) := by
          have hp : b0 = a0 + dyadLen (2 * m) := by simp only [a0, b0, dyadLen]; ring
          rw [hp]; field_simp [hL.ne']; ring
        rw [ha_eq, hb_eq, inv_inv, smul_eq_mul] at hcv
        have hint_eq : ∫ x in a0..b0, (iteratedDeriv r.val (h_m m) x) ^ 2 =
            (dyadLen (2 * m))⁻¹ ^ (2 * r.val) *
              ∫ u in (0 : ℝ)..1, (iteratedDeriv r.val g_m.1 u) ^ 2 := by
          calc ∫ x in a0..b0, (iteratedDeriv r.val (h_m m) x) ^ 2
              = ∫ x in a0..b0, ((dyadLen (2 * m))⁻¹ ^ (2 * r.val + 1)) *
                  (iteratedDeriv r.val g_m.1
                    ((dyadLen (2 * m))⁻¹ * x + (- a0 / dyadLen (2 * m)))) ^ 2 :=
                intervalIntegral.integral_congr fun x _ => by
                  rw [iteratedDeriv_evenTerm m g_m.2.1 r.val x, mul_pow, mul_pow, inv_pow,
                    Real.sq_sqrt hL.le, ← pow_mul, mul_comm r.val 2, ← mul_assoc, ← pow_succ']
                  congr 3; simp only [a0]; ring
            _ = (dyadLen (2 * m))⁻¹ ^ (2 * r.val + 1) *
                (dyadLen (2 * m) * ∫ u in (0 : ℝ)..1, (iteratedDeriv r.val g_m.1 u) ^ 2) := by
                rw [intervalIntegral.integral_const_mul, hcv]
            _ = (dyadLen (2 * m))⁻¹ ^ (2 * r.val) *
                ∫ u in (0 : ℝ)..1, (iteratedDeriv r.val g_m.1 u) ^ 2 := by
                rw [pow_succ (dyadLen (2 * m))⁻¹ (2 * r.val),
                  mul_assoc ((dyadLen (2 * m))⁻¹ ^ (2 * r.val)),
                  ← mul_assoc (dyadLen (2 * m))⁻¹, inv_mul_cancel₀ hL.ne', one_mul]
        rw [hint_eq]
        have hL_ge : (1 : ℝ) ≤ (dyadLen (2 * m))⁻¹ := by
          rw [one_le_inv₀ hL]; linarith [dyadLen_le_quarter (2 * m)]
        have hpow_le : (dyadLen (2 * m))⁻¹ ^ (2 * r.val) ≤
            (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) := by
          calc (dyadLen (2 * m))⁻¹ ^ (2 * r.val)
              ≤ (dyadLen (2 * m))⁻¹ ^ (2 * k) :=
                pow_le_pow_right₀ hL_ge (by have := r.isLt; omega)
            _ ≤ (8 * (2 : ℝ) ^ (zToNat m)) ^ (2 * k) :=
                pow_le_pow_left₀ (by positivity) (dyadLen_inv_bounds m).2.1 _
            _ = (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) := mul_pow _ _ _
        exact mul_le_mul_of_nonneg_right hpow_le
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
      have hfc : fCoeff u_m.1 = (rapidSlice s m).1 := funext (fCoeff_fSynth (rapidSlice s m))
      have hgm_bd : normA k g_m.1 ≤ C1 * CF * normS k (rapidSlice s m).1 := by
        have h1 : normA k g_m.1 ≤ C1 * normC k u_m.1 := by
          have := hC1 u_m; linarith [normA_nonneg k (step1Fwd u_m).1.1]
        have h2 : normC k u_m.1 ≤ CF * normS k (rapidSlice s m).1 := by
          have := (hCF u_m).2.2; rwa [hfc] at this
        calc normA k g_m.1 ≤ C1 * normC k u_m.1 := h1
          _ ≤ C1 * (CF * normS k (rapidSlice s m).1) := mul_le_mul_of_nonneg_left h2 hC1_pos.le
          _ = C1 * CF * normS k (rapidSlice s m).1 := by ring
      calc normA k (h_m m)
          ≤ ∑ r : Fin (k + 1), (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
              ∫ u in (0 : ℝ)..1, (iteratedDeriv r.val g_m.1 u) ^ 2 :=
            Finset.sum_le_sum fun r _ => hr_int r
        _ = (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normA k g_m.1 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (8 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) *
              (C1 * CF * normS k (rapidSlice s m).1) :=
            mul_le_mul_of_nonneg_left hgm_bd (by positivity)
        _ = C_even * (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1) := by
            simp only [C_even]; ring
    refine le_of_tendsto htend_sum (Eventually.of_forall fun N => ?_)
    have hgb := rapidSlice_global_bound s k
    calc ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ), normA k (h_m m)
        ≤ ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
            C_even * (((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1) :=
          Finset.sum_le_sum fun m _ => hm_bd m
      _ = C_even * ∑ m ∈ Finset.Icc (- (N : ℤ)) (N : ℤ),
            ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_even * ∑' m : ℤ, ((2 : ℝ) ^ (zToNat m)) ^ (2 * k) * normS k (rapidSlice s m).1 :=
          mul_le_mul_of_nonneg_left
            (hgb.1.sum_le_tsum _ (fun m _ => mul_nonneg (by positivity) (normS_nonneg _ _)))
            (by positivity)
      _ ≤ C_even * normS k s.1 := mul_le_mul_of_nonneg_left hgb.2 (by positivity)
  change normA k (fun x => step34InvOdd s x + step34InvEven s x) ≤ _
  linarith [hadd, hodd_bd, heven_bd]

private lemma step34Fwd_step34Inv (s : RapidSeq) (N : ℕ) :
    (step34Fwd (step34Inv s)).1 N = s.1 N := by
  let h := step34Inv s
  let p := dyadBiject.symm N
  let m := p.1
  let n := p.2
  have hodd_eq : ∀ (m' : ℤ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (oddRes h m').1 t = (step1Fwd (fSynthPer (rapidSlice s m'))).1.1 t := by
    intro m' t ht
    let x := dyadPt (2 * m' + 1) + dyadLen (2 * m' + 1) * t
    have hL := dyadLen_pos (2 * m' + 1)
    have hp : dyadPt (2 * m' + 2) = dyadPt (2 * m' + 1) + dyadLen (2 * m' + 1) := by
      unfold dyadLen; ring
    have hx_Icc : x ∈ Icc (dyadPt (2 * m' + 1)) (dyadPt (2 * m' + 2)) :=
      ⟨by nlinarith [ht.1, hL], by nlinarith [ht.2, hL, hp]⟩
    have hx_mid : x ∈ Ioo (midEven m') (midEven (m' + 1)) := by
      have hb := midEven_bounds m'
      exact ⟨by linarith [hx_Icc.1, hb.2.1], by linarith [hx_Icc.2, hb.2.2]⟩
    have hodd_x : step34InvOdd s x =
        oddExtTerm m' (step1Fwd (fSynthPer (rapidSlice s m'))).1.1 x := by
      unfold step34InvOdd
      refine tsum_eq_single m' fun m'' hne => ?_
      refine oddExtTerm_eq_zero_of_notMem_mid m'' _ fun hm'' => ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := midEven_strictMono.monotone (by omega : m'' + 1 ≤ m')
        linarith [hm''.2, hx_mid.1]
      · have := midEven_strictMono.monotone (by omega : m' + 1 ≤ m'')
        linarith [hx_mid.2, hm''.1]
    have heven_x : step34InvEven s x = 0 := by
      unfold step34InvEven
      have h0 : (fun m'' : ℤ =>
          evenTerm m'' (step1Fwd (fSynthPer (rapidSlice s m''))).2.1 x) = fun _ => (0 : ℝ) := by
        ext m''
        refine evenTerm_eq_zero_of_notMem m'' _ fun hm'' => ?_
        rcases le_or_gt m'' m' with hle | hgt
        · have := dyadPt_strictMono.monotone (by omega : 2 * m'' + 1 ≤ 2 * m' + 1)
          linarith [hm''.2, hx_Icc.1]
        · have := dyadPt_strictMono.monotone (by omega : 2 * m' + 2 ≤ 2 * m'')
          linarith [hx_Icc.2, hm''.1]
      rw [h0, tsum_zero]
    change Real.sqrt (dyadLen (2 * m' + 1)) * (step34InvOdd s x + step34InvEven s x) = _
    rw [hodd_x, heven_x, add_zero, oddExtTerm_eq_on_Icc m' _ hx_Icc]
    have hsq : Real.sqrt (dyadLen (2 * m' + 1)) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have harg : (x - dyadPt (2 * m' + 1)) / dyadLen (2 * m' + 1) = t := by
      simp only [x]; field_simp [hL.ne']; ring
    rw [harg, mul_inv_cancel_left₀ hsq]
  have heven_eq : ∀ t : ℝ,
      (evenRes h m).1 t = (step1Fwd (fSynthPer (rapidSlice s m))).2.1 t := by
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · let x := dyadPt (2 * m) + dyadLen (2 * m) * t
      have hL := dyadLen_pos (2 * m)
      have hp : dyadPt (2 * m + 1) = dyadPt (2 * m) + dyadLen (2 * m) := by
        unfold dyadLen; ring
      have hx_oo : x ∈ Ioo (dyadPt (2 * m)) (dyadPt (2 * m + 1)) :=
        ⟨by nlinarith [ht.1, hL], by nlinarith [ht.2, hL, hp]⟩
      have heven_x : step34InvEven s x =
          evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1 x := by
        unfold step34InvEven
        refine tsum_eq_single m fun m'' hne => ?_
        refine evenTerm_eq_zero_of_notMem m'' _ fun hm'' => ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := dyadPt_strictMono.monotone (by omega : 2 * m'' + 1 ≤ 2 * m)
          linarith [hm''.2, hx_oo.1]
        · have := dyadPt_strictMono.monotone (by omega : 2 * m + 1 ≤ 2 * m'')
          linarith [hx_oo.2, hm''.1]
      have hodd_x : step34InvOdd s x =
          oddExtTerm (m - 1) (step1Fwd (fSynthPer (rapidSlice s (m - 1)))).1.1 x +
          oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1 x := by
        unfold step34InvOdd
        have hzero : ∀ m'' : ℤ, m'' ∉ ({m - 1, m} : Finset ℤ) →
            oddExtTerm m'' (step1Fwd (fSynthPer (rapidSlice s m''))).1.1 x = 0 := by
          intro m'' hm''
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm''
          refine oddExtTerm_eq_zero_of_notMem_mid m'' _ fun hmem => ?_
          rcases lt_or_gt_of_ne hm''.1 with hlt | hgt
          · have hle : m'' + 1 ≤ m - 1 := by omega
            have h1 := midEven_strictMono.monotone hle
            have h2 := (midEven_bounds (m - 1)).2.1
            have h3 := dyadLen_pos (2 * (m - 1) + 1)
            have h4 := dyadPt_strictMono.monotone (by omega : 2 * (m - 1) + 1 ≤ 2 * m)
            linarith [hmem.2, hx_oo.1]
          · have hge : m + 1 ≤ m'' := by omega
            have h1 := midEven_strictMono.monotone hge
            have h2 := (midEven_bounds m).2.2
            have h3 := dyadLen_pos (2 * m + 1)
            have h4 := dyadPt_strictMono.monotone (by omega : 2 * m + 1 ≤ 2 * m + 2)
            linarith [hmem.1, hx_oo.2]
        rw [tsum_eq_sum hzero, Finset.sum_pair (by omega : m - 1 ≠ m)]
      have hcongr1 : oddExtTerm (m - 1) (oddRes h (m - 1)).1 x =
          oddExtTerm (m - 1) (step1Fwd (fSynthPer (rapidSlice s (m - 1)))).1.1 x := by
        unfold oddExtTerm; rw [extBoth_congr_Icc (hodd_eq (m - 1))]
      have hcongr2 : oddExtTerm m (oddRes h m).1 x =
          oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1 x := by
        unfold oddExtTerm; rw [extBoth_congr_Icc (hodd_eq m)]
      change (if t ∈ Ioo (0 : ℝ) 1 then Real.sqrt (dyadLen (2 * m)) *
        ((step34InvOdd s x + step34InvEven s x) -
          oddExtTerm (m - 1) (oddRes h (m - 1)).1 x - oddExtTerm m (oddRes h m).1 x) else 0) = _
      simp only [ht, ↓reduceIte, hodd_x, heven_x, hcongr1, hcongr2]
      have hsq : Real.sqrt (dyadLen (2 * m)) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have harg : (x - dyadPt (2 * m)) / dyadLen (2 * m) = t := by
        simp only [x]; field_simp [hL.ne']; ring
      have hcancel : (oddExtTerm (m - 1) (step1Fwd (fSynthPer (rapidSlice s (m - 1)))).1.1 x +
          oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1 x +
          evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1 x) -
          oddExtTerm (m - 1) (step1Fwd (fSynthPer (rapidSlice s (m - 1)))).1.1 x -
          oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1 x =
          evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1 x := by ring
      rw [hcancel, evenTerm, harg, mul_inv_cancel_left₀ hsq]
    · rw [(evenRes h m).2.2 t ht, (step1Fwd (fSynthPer (rapidSlice s m))).2.2.2 t ht]
  have hu_eq : ∀ y, (step1Inv (oddRes h m) (evenRes h m)).1 y =
    (fSynthPer (rapidSlice s m)).1 y := by
    intro y
    have h1 : (step1Inv (oddRes h m) (evenRes h m)).1 y =
        (step1Inv (step1Fwd (fSynthPer (rapidSlice s m))).1
          (step1Fwd (fSynthPer (rapidSlice s m))).2).1 y := by
      change perExt (oddRes h m).1 y + perZero (evenRes h m).1 y =
        perExt (step1Fwd (fSynthPer (rapidSlice s m))).1.1 y +
          perZero (step1Fwd (fSynthPer (rapidSlice s m))).2.1 y
      rw [perExt_congr_Icc (hodd_eq m), funext heven_eq]
    rw [h1, step1Inv_step1Fwd]
  change fCoeff (step1Inv (oddRes h m) (evenRes h m)).1 n = s.1 N
  rw [funext hu_eq]
  change fCoeff (fSynth (rapidSlice s m).1) n = s.1 N
  rw [fCoeff_fSynth (rapidSlice s m) n]
  change s.1 (dyadBiject (dyadBiject.symm N)) = s.1 N
  rw [Equiv.apply_symm_apply]

private lemma step34Inv_step34Fwd (h : SmoothZero) (x : ℝ) :
    (step34Inv (step34Fwd h)).1 x = h.1 x := by
  let s := step34Fwd h
  have hrecon : ∀ m : ℤ,
      (∀ t ∈ Icc (0 : ℝ) 1, (step1Fwd (fSynthPer (rapidSlice s m))).1.1 t = (oddRes h m).1 t) ∧
      (∀ t, (step1Fwd (fSynthPer (rapidSlice s m))).2.1 t = (evenRes h m).1 t) := by
    intro m
    let u_m := step1Inv (oddRes h m) (evenRes h m)
    have hslice : (rapidSlice s m).1 = fCoeff u_m.1 := by
      ext n; simp only [rapidSlice, s, step34Fwd, step34FwdFun, Equiv.symm_apply_apply, u_m]
    have hsynth : fSynthPer (rapidSlice s m) = u_m := by
      apply Subtype.ext; ext y
      change fSynth (rapidSlice s m).1 y = u_m.1 y
      rw [hslice]; exact fSynth_fCoeff u_m y
    rw [hsynth]
    exact step1Fwd_step1Inv (oddRes h m) (evenRes h m)
  have hodd_c : ∀ (m : ℤ) (y : ℝ),
      oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1 y =
        oddExtTerm m (oddRes h m).1 y := fun m y => by
    unfold oddExtTerm; rw [extBoth_congr_Icc (hrecon m).1]
  have heven_c : ∀ (m : ℤ) (y : ℝ),
      evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1 y =
        evenTerm m (evenRes h m).1 y := fun m y => by
    unfold evenTerm; rw [(hrecon m).2]
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · obtain ⟨n, hxn⟩ := dyad_partition hx
    by_cases hev : n % 2 = 0
    · let m := n / 2
      have hnm : n = 2 * m := by omega
      rw [hnm] at hxn
      rcases eq_or_lt_of_le hxn.1 with hx_eq | hx_gt
      · -- x = dyadPt (2 * m), right endpoint of J_{2*(m-1)+1}
        subst hx_eq
        have hx_Icc : dyadPt (2 * m) ∈
            Icc (dyadPt (2 * (m - 1) + 1)) (dyadPt (2 * (m - 1) + 2)) := by
          rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega, show 2 * (m - 1) + 2 = 2 * m by omega]
          exact ⟨(dyadPt_strictMono (by omega : 2 * m - 1 < 2 * m)).le, le_refl _⟩
        have hx_mid : dyadPt (2 * m) ∈ Ioo (midEven (m - 1)) (midEven m) := by
          have hb1 := (midEven_bounds (m - 1)).2.1
          have hL1 := dyadLen_pos (2 * (m - 1) + 1)
          have hb2 := (midEven_bounds m).1
          exact ⟨by linarith [hx_Icc.1, hb1, hL1], hb2⟩
        have hodd_x : step34InvOdd s (dyadPt (2 * m)) = h.1 (dyadPt (2 * m)) := by
          unfold step34InvOdd
          simp_rw [hodd_c]
          rw [tsum_eq_single (m - 1) (fun m'' hne => by
            refine oddExtTerm_eq_zero_of_notMem_mid m'' _ fun hm'' => ?_
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := midEven_strictMono.monotone (by omega : m'' + 1 ≤ m - 1)
              linarith [hm''.2, hx_mid.1]
            · have := midEven_strictMono.monotone (by omega : m ≤ m'')
              linarith [hx_mid.2, hm''.1])]
          exact oddExtTerm_oddRes_eq_on_Icc h (m - 1) hx_Icc
        have heven_x : step34InvEven s (dyadPt (2 * m)) = 0 := by
          unfold step34InvEven
          simp_rw [heven_c]
          have h0 : (fun m'' : ℤ => evenTerm m'' (evenRes h m'').1 (dyadPt (2 * m))) =
              fun _ => (0 : ℝ) := by
            ext m''
            refine evenTerm_eq_zero_of_notMem m'' _ fun hm'' => ?_
            rcases lt_or_ge m'' m with hlt | hge
            · have := dyadPt_strictMono.monotone (by omega : 2 * m'' + 1 ≤ 2 * m)
              linarith [hm''.2]
            · have := dyadPt_strictMono.monotone (by omega : 2 * m ≤ 2 * m'')
              linarith [hm''.1]
          rw [h0, tsum_zero]
        change step34InvOdd s (dyadPt (2 * m)) + step34InvEven s (dyadPt (2 * m)) = _
        rw [hodd_x, heven_x, add_zero]
      · -- x ∈ Ioo (dyadPt (2 * m)) (dyadPt (2 * m + 1))
        have hx_oo : x ∈ Ioo (dyadPt (2 * m)) (dyadPt (2 * m + 1)) := ⟨hx_gt, hxn.2⟩
        have hodd_x : step34InvOdd s x =
            oddExtTerm (m - 1) (oddRes h (m - 1)).1 x + oddExtTerm m (oddRes h m).1 x := by
          unfold step34InvOdd
          simp_rw [hodd_c]
          have hzero : ∀ m'' : ℤ, m'' ∉ ({m - 1, m} : Finset ℤ) →
              oddExtTerm m'' (oddRes h m'').1 x = 0 := by
            intro m'' hm''
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm''
            refine oddExtTerm_eq_zero_of_notMem_mid m'' _ fun hmem => ?_
            rcases lt_or_gt_of_ne hm''.1 with hlt | hgt
            · have h1 := midEven_strictMono.monotone (by omega : m'' + 1 ≤ m - 1)
              have h2 := (midEven_bounds (m - 1)).2.1
              have h3 := dyadLen_pos (2 * (m - 1) + 1)
              have h4 := dyadPt_strictMono.monotone (by omega : 2 * (m - 1) + 1 ≤ 2 * m)
              linarith [hmem.2, hx_oo.1]
            · have h1 := midEven_strictMono.monotone (by omega : m + 1 ≤ m'')
              have h2 := (midEven_bounds m).2.2
              have h3 := dyadLen_pos (2 * m + 1)
              have h4 := dyadPt_strictMono.monotone (by omega : 2 * m + 1 ≤ 2 * m + 2)
              linarith [hmem.1, hx_oo.2]
          rw [tsum_eq_sum hzero, Finset.sum_pair (by omega : m - 1 ≠ m)]
        have heven_x : step34InvEven s x =
            h.1 x - oddExtTerm (m - 1) (oddRes h (m - 1)).1 x - oddExtTerm m (oddRes h m).1 x := by
          unfold step34InvEven
          simp_rw [heven_c]
          rw [tsum_eq_single m (fun m'' hne => by
            refine evenTerm_eq_zero_of_notMem m'' _ fun hm'' => ?_
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := dyadPt_strictMono.monotone (by omega : 2 * m'' + 1 ≤ 2 * m)
              linarith [hm''.2, hx_oo.1]
            · have := dyadPt_strictMono.monotone (by omega : 2 * m + 1 ≤ 2 * m'')
              linarith [hx_oo.2, hm''.1])]
          unfold evenTerm
          have hL := dyadLen_pos (2 * m)
          have hp : dyadPt (2 * m + 1) = dyadPt (2 * m) + dyadLen (2 * m) := by
            unfold dyadLen; ring
          set t := (x - dyadPt (2 * m)) / dyadLen (2 * m)
          have ht : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨div_pos (sub_pos.mpr hx_oo.1) hL, (div_lt_one hL).mpr (by linarith [hx_oo.2])⟩
          have harg : dyadPt (2 * m) + dyadLen (2 * m) * t = x := by
            simp only [t]; field_simp [hL.ne']; ring
          have hsq : Real.sqrt (dyadLen (2 * m)) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
          change (Real.sqrt (dyadLen (2 * m)))⁻¹ *
            (if t ∈ Ioo (0 : ℝ) 1 then Real.sqrt (dyadLen (2 * m)) *
              (h.1 (dyadPt (2 * m) + dyadLen (2 * m) * t) -
                oddExtTerm (m - 1) (oddRes h (m - 1)).1 (dyadPt (2 * m) + dyadLen (2 * m) * t) -
                oddExtTerm m (oddRes h m).1 (dyadPt (2 * m) + dyadLen (2 * m) * t)) else 0) = _
          simp only [ht, ↓reduceIte, harg]
          rw [inv_mul_cancel_left₀ hsq]
        change step34InvOdd s x + step34InvEven s x = h.1 x
        rw [hodd_x, heven_x]; ring
    · -- n is odd: n = 2 * m + 1
      let m := (n - 1) / 2
      have hnm : n = 2 * m + 1 := by omega
      rw [hnm, show 2 * m + 1 + 1 = 2 * m + 2 by omega] at hxn
      have hx_Icc : x ∈ Icc (dyadPt (2 * m + 1)) (dyadPt (2 * m + 2)) := ⟨hxn.1, hxn.2.le⟩
      have hx_mid : x ∈ Ioo (midEven m) (midEven (m + 1)) := by
        have hb := midEven_bounds m
        have hL := dyadLen_pos (2 * m + 1)
        exact ⟨by linarith [hx_Icc.1, hb.2.1], by linarith [hx_Icc.2, hb.2.2]⟩
      have hodd_x : step34InvOdd s x = h.1 x := by
        unfold step34InvOdd
        simp_rw [hodd_c]
        rw [tsum_eq_single m (fun m'' hne => by
          refine oddExtTerm_eq_zero_of_notMem_mid m'' _ fun hm'' => ?_
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := midEven_strictMono.monotone (by omega : m'' + 1 ≤ m)
            linarith [hm''.2, hx_mid.1]
          · have := midEven_strictMono.monotone (by omega : m + 1 ≤ m'')
            linarith [hx_mid.2, hm''.1])]
        exact oddExtTerm_oddRes_eq_on_Icc h m hx_Icc
      have heven_x : step34InvEven s x = 0 := by
        unfold step34InvEven
        simp_rw [heven_c]
        have h0 : (fun m'' : ℤ => evenTerm m'' (evenRes h m'').1 x) = fun _ => (0 : ℝ) := by
          ext m''
          refine evenTerm_eq_zero_of_notMem m'' _ fun hm'' => ?_
          rcases le_or_gt m'' m with hle | hgt
          · have := dyadPt_strictMono.monotone (by omega : 2 * m'' + 1 ≤ 2 * m + 1)
            linarith [hm''.2, hx_Icc.1]
          · have := dyadPt_strictMono.monotone (by omega : 2 * m + 2 ≤ 2 * m'')
            linarith [hx_Icc.2, hm''.1]
        rw [h0, tsum_zero]
      change step34InvOdd s x + step34InvEven s x = h.1 x
      rw [hodd_x, heven_x, add_zero]
  · rw [(step34Inv s).2.2 x hx, h.2.2 x hx]

/-! #### Linearity of `step34Inv` (needed for linearity of `Ψ`) -/

private lemma rapidSeq_add_summable (s₁ s₂ : RapidSeq) (k : ℕ) :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ k * (s₁.1 n + s₂.1 n)) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (((s₁.2 k).add (s₂.2 k)).mul_left 2)
  have hsq := sq_nonneg (((n : ℝ) + 1) ^ k * s₁.1 n - ((n : ℝ) + 1) ^ k * s₂.1 n)
  nlinarith

private lemma rapidSeq_smul_summable (c : ℝ) (s : RapidSeq) (k : ℕ) :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ k * (c * s.1 n)) ^ 2) := by
  have heq : (fun n : ℕ => (((n : ℝ) + 1) ^ k * (c * s.1 n)) ^ 2) =
      fun n : ℕ => c ^ 2 * (((n : ℝ) + 1) ^ k * s.1 n) ^ 2 := by ext n; ring
  rw [heq]; exact (s.2 k).mul_left _

private lemma step34Inv_add (s₁ s₂ : RapidSeq) (x : ℝ) :
    (step34Inv ⟨fun n => s₁.1 n + s₂.1 n, rapidSeq_add_summable s₁ s₂⟩).1 x =
      (step34Inv s₁).1 x + (step34Inv s₂).1 x := by
  let s12 : RapidSeq := ⟨fun n => s₁.1 n + s₂.1 n, rapidSeq_add_summable s₁ s₂⟩
  have hodd_term : ∀ m : ℤ,
      oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s12 m))).1.1 x =
        oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s₁ m))).1.1 x +
        oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s₂ m))).1.1 x := by
    intro m
    have hfs : fSynthPer (rapidSlice s12 m) =
        ⟨fun y => (fSynthPer (rapidSlice s₁ m)).1 y + (fSynthPer (rapidSlice s₂ m)).1 y,
          (fSynthPer (rapidSlice s₁ m)).2.1.add (fSynthPer (rapidSlice s₂ m)).2.1,
          (fSynthPer (rapidSlice s₁ m)).2.2.add (fSynthPer (rapidSlice s₂ m)).2.2⟩ := by
      apply Subtype.ext; ext y; exact fSynth_add (rapidSlice s₁ m) (rapidSlice s₂ m) y
    have h1 := step1Fwd_add (fSynthPer (rapidSlice s₁ m)) (fSynthPer (rapidSlice s₂ m))
    rw [hfs]
    have hfn : (step1Fwd ⟨fun y => (fSynthPer (rapidSlice s₁ m)).1 y +
        (fSynthPer (rapidSlice s₂ m)).1 y,
        (fSynthPer (rapidSlice s₁ m)).2.1.add (fSynthPer (rapidSlice s₂ m)).2.1,
        (fSynthPer (rapidSlice s₁ m)).2.2.add (fSynthPer (rapidSlice s₂ m)).2.2⟩).1.1 =
        fun y => (step1Fwd (fSynthPer (rapidSlice s₁ m))).1.1 y +
          (step1Fwd (fSynthPer (rapidSlice s₂ m))).1.1 y := funext h1.1
    rw [hfn]
    unfold oddExtTerm
    rw [extBoth_add (step1Fwd (fSynthPer (rapidSlice s₁ m))).1.2
      (step1Fwd (fSynthPer (rapidSlice s₂ m))).1.2]
    ring
  have heven_term : ∀ m : ℤ,
      evenTerm m (step1Fwd (fSynthPer (rapidSlice s12 m))).2.1 x =
        evenTerm m (step1Fwd (fSynthPer (rapidSlice s₁ m))).2.1 x +
        evenTerm m (step1Fwd (fSynthPer (rapidSlice s₂ m))).2.1 x := by
    intro m
    have hfs : fSynthPer (rapidSlice s12 m) =
        ⟨fun y => (fSynthPer (rapidSlice s₁ m)).1 y + (fSynthPer (rapidSlice s₂ m)).1 y,
          (fSynthPer (rapidSlice s₁ m)).2.1.add (fSynthPer (rapidSlice s₂ m)).2.1,
          (fSynthPer (rapidSlice s₁ m)).2.2.add (fSynthPer (rapidSlice s₂ m)).2.2⟩ := by
      apply Subtype.ext; ext y; exact fSynth_add (rapidSlice s₁ m) (rapidSlice s₂ m) y
    have h1 := step1Fwd_add (fSynthPer (rapidSlice s₁ m)) (fSynthPer (rapidSlice s₂ m))
    rw [hfs]; unfold evenTerm; rw [h1.2]; ring
  have hodd_sum : step34InvOdd s12 x = step34InvOdd s₁ x + step34InvOdd s₂ x := by
    unfold step34InvOdd
    by_cases hex : ∃ m₀ : ℤ, x ∈ Ioo (midEven m₀) (midEven (m₀ + 1))
    · obtain ⟨m₀, hm₀⟩ := hex
      have hzero : ∀ (t : RapidSeq) (m : ℤ), m ≠ m₀ →
          oddExtTerm m (step1Fwd (fSynthPer (rapidSlice t m))).1.1 x = 0 := by
        intro t m hne
        refine oddExtTerm_eq_zero_of_notMem_mid m _ fun hm => ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := midEven_strictMono.monotone (by omega : m + 1 ≤ m₀); linarith [hm.2, hm₀.1]
        · have := midEven_strictMono.monotone (by omega : m₀ + 1 ≤ m); linarith [hm₀.2, hm.1]
      rw [tsum_eq_single m₀ (hzero s12), tsum_eq_single m₀ (hzero s₁),
        tsum_eq_single m₀ (hzero s₂)]
      exact hodd_term m₀
    · push Not at hex
      have hzero : ∀ (t : RapidSeq),
          (fun m : ℤ => oddExtTerm m (step1Fwd (fSynthPer (rapidSlice t m))).1.1 x) =
            fun _ => (0 : ℝ) :=
        fun t => funext fun m => oddExtTerm_eq_zero_of_notMem_mid m _ (hex m)
      rw [hzero s12, hzero s₁, hzero s₂, tsum_zero, add_zero]
  have heven_sum : step34InvEven s12 x = step34InvEven s₁ x + step34InvEven s₂ x := by
    unfold step34InvEven
    by_cases hex : ∃ m₀ : ℤ, x ∈ Ioo (dyadPt (2 * m₀)) (dyadPt (2 * m₀ + 1))
    · obtain ⟨m₀, hm₀⟩ := hex
      have hzero : ∀ (t : RapidSeq) (m : ℤ), m ≠ m₀ →
          evenTerm m (step1Fwd (fSynthPer (rapidSlice t m))).2.1 x = 0 := by
        intro t m hne
        refine evenTerm_eq_zero_of_notMem m _ fun hm => ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := dyadPt_strictMono.monotone (by omega : 2 * m + 1 ≤ 2 * m₀)
          linarith [hm.2, hm₀.1]
        · have := dyadPt_strictMono.monotone (by omega : 2 * m₀ + 1 ≤ 2 * m)
          linarith [hm₀.2, hm.1]
      rw [tsum_eq_single m₀ (hzero s12), tsum_eq_single m₀ (hzero s₁),
        tsum_eq_single m₀ (hzero s₂)]
      exact heven_term m₀
    · push Not at hex
      have hzero : ∀ (t : RapidSeq),
          (fun m : ℤ => evenTerm m (step1Fwd (fSynthPer (rapidSlice t m))).2.1 x) =
            fun _ => (0 : ℝ) :=
        fun t => funext fun m => evenTerm_eq_zero_of_notMem m _ (hex m)
      rw [hzero s12, hzero s₁, hzero s₂, tsum_zero, add_zero]
  change step34InvOdd s12 x + step34InvEven s12 x =
    (step34InvOdd s₁ x + step34InvEven s₁ x) + (step34InvOdd s₂ x + step34InvEven s₂ x)
  rw [hodd_sum, heven_sum]; ring

private lemma step34Inv_smul (c : ℝ) (s : RapidSeq) (x : ℝ) :
    (step34Inv ⟨fun n => c * s.1 n, rapidSeq_smul_summable c s⟩).1 x =
      c * (step34Inv s).1 x := by
  let cs : RapidSeq := ⟨fun n => c * s.1 n, rapidSeq_smul_summable c s⟩
  have hodd_term : ∀ m : ℤ,
      oddExtTerm m (step1Fwd (fSynthPer (rapidSlice cs m))).1.1 x =
        c * oddExtTerm m (step1Fwd (fSynthPer (rapidSlice s m))).1.1 x := by
    intro m
    have hfs : fSynthPer (rapidSlice cs m) =
        ⟨fun y => c * (fSynthPer (rapidSlice s m)).1 y,
          contDiff_const.mul (fSynthPer (rapidSlice s m)).2.1,
          fun y => by simp [(fSynthPer (rapidSlice s m)).2.2 y]⟩ := by
      apply Subtype.ext; ext y; exact fSynth_smul c (rapidSlice s m).1 y
    have h1 := step1Fwd_smul c (fSynthPer (rapidSlice s m))
    rw [hfs]
    have hfn : (step1Fwd ⟨fun y => c * (fSynthPer (rapidSlice s m)).1 y,
        contDiff_const.mul (fSynthPer (rapidSlice s m)).2.1,
        fun y => by simp [(fSynthPer (rapidSlice s m)).2.2 y]⟩).1.1 =
        fun y => c * (step1Fwd (fSynthPer (rapidSlice s m))).1.1 y := funext h1.1
    rw [hfn]; unfold oddExtTerm; rw [extBoth_smul]; ring
  have heven_term : ∀ m : ℤ,
      evenTerm m (step1Fwd (fSynthPer (rapidSlice cs m))).2.1 x =
        c * evenTerm m (step1Fwd (fSynthPer (rapidSlice s m))).2.1 x := by
    intro m
    have hfs : fSynthPer (rapidSlice cs m) =
        ⟨fun y => c * (fSynthPer (rapidSlice s m)).1 y,
          contDiff_const.mul (fSynthPer (rapidSlice s m)).2.1,
          fun y => by simp [(fSynthPer (rapidSlice s m)).2.2 y]⟩ := by
      apply Subtype.ext; ext y; exact fSynth_smul c (rapidSlice s m).1 y
    have h1 := step1Fwd_smul c (fSynthPer (rapidSlice s m))
    rw [hfs]; unfold evenTerm; rw [h1.2]; ring
  have hodd_sum : step34InvOdd cs x = c * step34InvOdd s x := by
    unfold step34InvOdd; simp_rw [hodd_term]; exact tsum_mul_left
  have heven_sum : step34InvEven cs x = c * step34InvEven s x := by
    unfold step34InvEven; simp_rw [heven_term]; exact tsum_mul_left
  change step34InvOdd cs x + step34InvEven cs x = c * (step34InvOdd s x + step34InvEven s x)
  rw [hodd_sum, heven_sum]; ring

/-! #### 6D. Step 5: Full graded isomorphism `Ψ : SmoothIcc ≃ RapidSeq` -/

private noncomputable def Ψ (f : SmoothIcc) : RapidSeq :=
  let p := step2Fwd f
  fCoeffRapid (step1Inv p.1 (step34Inv (fCoeffRapid p.2)))

private noncomputable def Φ (s : RapidSeq) : SmoothIcc :=
  let q := step1Fwd (fSynthPer s)
  step2Inv q.1 (fSynthPer (step34Fwd q.2))

private lemma Ψ_Φ (s : RapidSeq) (n : ℕ) : (Ψ (Φ s)).1 n = s.1 n := by
  let q := step1Fwd (fSynthPer s)
  let u := fSynthPer (step34Fwd q.2)
  let p := step2Fwd (step2Inv q.1 u)
  have h2 := step2Fwd_step2Inv q.1 u
  have hp2 : p.2 = u := Subtype.ext (funext h2.2)
  have hfc_u : fCoeffRapid p.2 = step34Fwd q.2 := by
    apply Subtype.ext; ext m
    rw [hp2]; exact fCoeff_fSynth (step34Fwd q.2) m
  have hg : step34Inv (fCoeffRapid p.2) = q.2 := by
    rw [hfc_u]
    apply Subtype.ext; ext x
    exact step34Inv_step34Fwd q.2 x
  have hv : step1Inv p.1 (step34Inv (fCoeffRapid p.2)) = fSynthPer s := by
    rw [hg]
    apply Subtype.ext; ext x
    have h1 : (step1Inv p.1 q.2).1 x = (step1Inv q.1 q.2).1 x := by
      change perExt p.1.1 x + perZero q.2.1 x = perExt q.1.1 x + perZero q.2.1 x
      rw [perExt_congr_Icc h2.1]
    rw [h1, step1Inv_step1Fwd]
  change (fCoeffRapid (step1Inv p.1 (step34Inv (fCoeffRapid p.2)))).1 n = s.1 n
  rw [hv]
  exact fCoeff_fSynth s n

private lemma Φ_Ψ (f : SmoothIcc) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (Φ (Ψ f)).1 x = f.1 x := by
  let p := step2Fwd f
  let g := step34Inv (fCoeffRapid p.2)
  let v := step1Inv p.1 g
  have hvs : fSynthPer (Ψ f) = v := by
    apply Subtype.ext; ext y
    exact fSynth_fCoeff v y
  have h1 := step1Fwd_step1Inv p.1 g
  let q := step1Fwd (fSynthPer (Ψ f))
  have hq1 : ∀ t ∈ Icc (0 : ℝ) 1, q.1.1 t = p.1.1 t := by
    intro t ht; simp only [q, hvs]; exact h1.1 t ht
  have hq2 : q.2 = g := by
    apply Subtype.ext; ext t; simp only [q, hvs]; exact h1.2 t
  have hs1 : step34Fwd q.2 = fCoeffRapid p.2 := by
    rw [hq2]
    apply Subtype.ext; ext n
    exact step34Fwd_step34Inv (fCoeffRapid p.2) n
  have hu : fSynthPer (step34Fwd q.2) = p.2 := by
    rw [hs1]
    apply Subtype.ext; ext y
    exact fSynth_fCoeff p.2 y
  change (step2Inv q.1 (fSynthPer (step34Fwd q.2))).1 x = f.1 x
  rw [hu]
  have hcongr : (step2Inv q.1 p.2).1 x = (step2Inv p.1 p.2).1 x := by
    change extBoth q.1.1 (3 * x) + extBoth (step1Fwd p.2).1.1 (3 * x - 2) +
        (step1Fwd p.2).2.1 (3 * x - 1) =
      extBoth p.1.1 (3 * x) + extBoth (step1Fwd p.2).1.1 (3 * x - 2) +
        (step1Fwd p.2).2.1 (3 * x - 1)
    rw [extBoth_congr_Icc hq1]
  rw [hcongr]
  exact step2Inv_step2Fwd f hx

private lemma Ψ_add (f₁ f₂ : SmoothIcc) (n : ℕ) :
    (Ψ ⟨fun x => f₁.1 x + f₂.1 x, f₁.2.add f₂.2⟩).1 n = (Ψ f₁).1 n + (Ψ f₂).1 n := by
  let f12 : SmoothIcc := ⟨fun x => f₁.1 x + f₂.1 x, f₁.2.add f₂.2⟩
  have h2 := step2Fwd_add f₁ f₂
  have hp1 : (step2Fwd f12).1 = ⟨fun x => (step2Fwd f₁).1.1 x + (step2Fwd f₂).1.1 x,
      (step2Fwd f₁).1.2.add (step2Fwd f₂).1.2⟩ := Subtype.ext (funext h2.1)
  have hp2 : (step2Fwd f12).2 = ⟨fun x => (step2Fwd f₁).2.1 x + (step2Fwd f₂).2.1 x,
      (step2Fwd f₁).2.2.1.add (step2Fwd f₂).2.2.1,
      (step2Fwd f₁).2.2.2.add (step2Fwd f₂).2.2.2⟩ := Subtype.ext (funext h2.2)
  have hs : fCoeffRapid (step2Fwd f12).2 =
      ⟨fun m => (fCoeffRapid (step2Fwd f₁).2).1 m + (fCoeffRapid (step2Fwd f₂).2).1 m,
        rapidSeq_add_summable _ _⟩ := by
    apply Subtype.ext; ext m; rw [hp2]
    exact fCoeff_add (step2Fwd f₁).2.2.1.continuous (step2Fwd f₂).2.2.1.continuous m
  have hg : step34Inv (fCoeffRapid (step2Fwd f12).2) =
      ⟨fun x => (step34Inv (fCoeffRapid (step2Fwd f₁).2)).1 x +
          (step34Inv (fCoeffRapid (step2Fwd f₂).2)).1 x,
        (step34Inv (fCoeffRapid (step2Fwd f₁).2)).2.1.add
          (step34Inv (fCoeffRapid (step2Fwd f₂).2)).2.1,
        fun x hx => by
          dsimp only
          rw [(step34Inv (fCoeffRapid (step2Fwd f₁).2)).2.2 x hx,
            (step34Inv (fCoeffRapid (step2Fwd f₂).2)).2.2 x hx, add_zero]⟩ := by
    apply Subtype.ext; ext x; rw [hs]
    exact step34Inv_add _ _ x
  have hv : step1Inv (step2Fwd f12).1 (step34Inv (fCoeffRapid (step2Fwd f12).2)) =
      ⟨fun x => (step1Inv (step2Fwd f₁).1 (step34Inv (fCoeffRapid (step2Fwd f₁).2))).1 x +
          (step1Inv (step2Fwd f₂).1 (step34Inv (fCoeffRapid (step2Fwd f₂).2))).1 x,
        (step1Inv (step2Fwd f₁).1 (step34Inv (fCoeffRapid (step2Fwd f₁).2))).2.1.add
          (step1Inv (step2Fwd f₂).1 (step34Inv (fCoeffRapid (step2Fwd f₂).2))).2.1,
        (step1Inv (step2Fwd f₁).1 (step34Inv (fCoeffRapid (step2Fwd f₁).2))).2.2.add
          (step1Inv (step2Fwd f₂).1 (step34Inv (fCoeffRapid (step2Fwd f₂).2))).2.2⟩ := by
    apply Subtype.ext; ext x; rw [hp1, hg]
    exact step1Inv_add _ _ _ _ x
  change fCoeff (step1Inv (step2Fwd f12).1 (step34Inv (fCoeffRapid (step2Fwd f12).2))).1 n = _
  rw [hv]
  exact fCoeff_add
    (step1Inv (step2Fwd f₁).1 (step34Inv (fCoeffRapid (step2Fwd f₁).2))).2.1.continuous
    (step1Inv (step2Fwd f₂).1 (step34Inv (fCoeffRapid (step2Fwd f₂).2))).2.1.continuous n

private lemma Ψ_smul (c : ℝ) (f : SmoothIcc) (n : ℕ) :
    (Ψ ⟨fun x => c * f.1 x, contDiff_const.mul f.2⟩).1 n = c * (Ψ f).1 n := by
  let cf : SmoothIcc := ⟨fun x => c * f.1 x, contDiff_const.mul f.2⟩
  have h2 := step2Fwd_smul c f
  have hp1 : (step2Fwd cf).1 = ⟨fun x => c * (step2Fwd f).1.1 x,
      contDiff_const.mul (step2Fwd f).1.2⟩ := Subtype.ext (funext h2.1)
  have hp2 : (step2Fwd cf).2 = ⟨fun x => c * (step2Fwd f).2.1 x,
      contDiff_const.mul (step2Fwd f).2.2.1,
      fun y => by simp [(step2Fwd f).2.2.2 y]⟩ := Subtype.ext (funext h2.2)
  have hs : fCoeffRapid (step2Fwd cf).2 =
      ⟨fun m => c * (fCoeffRapid (step2Fwd f).2).1 m, rapidSeq_smul_summable c _⟩ := by
    apply Subtype.ext; ext m; rw [hp2]; exact fCoeff_smul c _ m
  have hg : step34Inv (fCoeffRapid (step2Fwd cf).2) =
      ⟨fun x => c * (step34Inv (fCoeffRapid (step2Fwd f).2)).1 x,
        contDiff_const.mul (step34Inv (fCoeffRapid (step2Fwd f).2)).2.1,
        fun x hx => by
          dsimp only; rw [(step34Inv (fCoeffRapid (step2Fwd f).2)).2.2 x hx, mul_zero]⟩ := by
    apply Subtype.ext; ext x; rw [hs]; exact step34Inv_smul c _ x
  have hv : step1Inv (step2Fwd cf).1 (step34Inv (fCoeffRapid (step2Fwd cf).2)) =
      ⟨fun x => c * (step1Inv (step2Fwd f).1 (step34Inv (fCoeffRapid (step2Fwd f).2))).1 x,
        contDiff_const.mul (step1Inv (step2Fwd f).1 (step34Inv (fCoeffRapid (step2Fwd f).2))).2.1,
        fun y => by
          simp [(step1Inv (step2Fwd f).1 (step34Inv (fCoeffRapid (step2Fwd f).2))).2.2 y]⟩ := by
    apply Subtype.ext; ext x; rw [hp1, hg]; exact step1Inv_smul c _ _ x
  change fCoeff (step1Inv (step2Fwd cf).1 (step34Inv (fCoeffRapid (step2Fwd cf).2))).1 n = _
  rw [hv]; exact fCoeff_smul c _ n

private lemma Φ_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ s : RapidSeq, normA k (Φ s).1 ≤ C * normS k s.1 := by
  obtain ⟨_, _, CF, hCF_pos, hCF⟩ := fCoeff_rapid_and_equiv k
  obtain ⟨C1F, hC1F_pos, hC1F⟩ := step1Fwd_bounds k
  obtain ⟨C34F, hC34F_pos, hC34F⟩ := step34Fwd_bounds k
  obtain ⟨C2I, hC2I_pos, hC2I⟩ := step2Inv_bounds k
  refine ⟨C2I * (1 + CF * C34F) * C1F * CF, by positivity, fun s => ?_⟩
  let v := fSynthPer s
  let q := step1Fwd v
  let s1 := step34Fwd q.2
  let u := fSynthPer s1
  have hv : normC k v.1 ≤ CF * normS k s.1 := by
    have := (hCF v).2.2
    have hfc : fCoeff v.1 = s.1 := funext (fCoeff_fSynth s)
    rwa [hfc] at this
  have hq := hC1F v
  have hs1 := hC34F q.2
  have hu : normC k u.1 ≤ CF * normS k s1.1 := by
    have := (hCF u).2.2
    have hfc : fCoeff u.1 = s1.1 := funext (fCoeff_fSynth s1)
    rwa [hfc] at this
  have h2 := hC2I q.1 u
  have hqu : normA k q.1.1 + normC k u.1 ≤ (1 + CF * C34F) * (normA k q.1.1 + normA k q.2.1) := by
    have hu2 : normC k u.1 ≤ CF * C34F * normA k q.2.1 := by
      calc normC k u.1 ≤ CF * normS k s1.1 := hu
        _ ≤ CF * (C34F * normA k q.2.1) := mul_le_mul_of_nonneg_left hs1 hCF_pos.le
        _ = CF * C34F * normA k q.2.1 := by ring
    have hnn1 := normA_nonneg k q.1.1
    have hnn2 := normA_nonneg k q.2.1
    have hcf_nn : 0 ≤ CF * C34F := by positivity
    nlinarith
  calc normA k (Φ s).1
      ≤ C2I * (normA k q.1.1 + normC k u.1) := h2
    _ ≤ C2I * ((1 + CF * C34F) * (normA k q.1.1 + normA k q.2.1)) :=
        mul_le_mul_of_nonneg_left hqu hC2I_pos.le
    _ ≤ C2I * ((1 + CF * C34F) * (C1F * normC k v.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) hC2I_pos.le
    _ ≤ C2I * ((1 + CF * C34F) * (C1F * (CF * normS k s.1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hC1F_pos.le) (by positivity))
          hC2I_pos.le
    _ = C2I * (1 + CF * C34F) * C1F * CF * normS k s.1 := by ring

private lemma Ψ_bounds (k : ℕ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ f : SmoothIcc,
      c * normA k f.1 ≤ normS k (Ψ f).1 ∧ normS k (Ψ f).1 ≤ C * normA k f.1 := by
  obtain ⟨cF, hcF_pos, _, _, hF⟩ := fCoeff_rapid_and_equiv k
  obtain ⟨C1I, hC1I_pos, hC1I⟩ := step1Inv_bounds k
  obtain ⟨C34I, hC34I_pos, hC34I⟩ := step34Inv_bounds k
  obtain ⟨C2F, hC2F_pos, hC2F⟩ := step2Fwd_bounds k
  obtain ⟨CΦ, hCΦ_pos, hCΦ⟩ := Φ_bounds k
  refine ⟨CΦ⁻¹, by positivity, cF⁻¹ * C1I * (1 + C34I * cF⁻¹) * C2F, by positivity, fun f => ?_⟩
  constructor
  · have hcongr : normA k f.1 = normA k (Φ (Ψ f)).1 :=
      normA_congr_Icc k f.2 (Φ (Ψ f)).2 fun x hx => (Φ_Ψ f hx).symm
    have hle : normA k f.1 ≤ CΦ * normS k (Ψ f).1 := by rw [hcongr]; exact hCΦ (Ψ f)
    rw [← div_eq_inv_mul, div_le_iff₀ hCΦ_pos, mul_comm]; exact hle
  · let p := step2Fwd f
    let s1 := fCoeffRapid p.2
    let g := step34Inv s1
    let v := step1Inv p.1 g
    have hv : normS k (Ψ f).1 ≤ cF⁻¹ * normC k v.1 := by
      have := (hF v).2.1
      rw [← div_eq_inv_mul, le_div_iff₀ hcF_pos, mul_comm]; exact this
    have h1 := hC1I p.1 g
    have hg := hC34I s1
    have hs1 : normS k s1.1 ≤ cF⁻¹ * normC k p.2.1 := by
      have := (hF p.2).2.1
      rw [← div_eq_inv_mul, le_div_iff₀ hcF_pos, mul_comm]; exact this
    have h2 := hC2F f
    have hpg : normA k p.1.1 + normA k g.1 ≤
      (1 + C34I * cF⁻¹) * (normA k p.1.1 + normC k p.2.1) := by
      have hg2 : normA k g.1 ≤ C34I * cF⁻¹ * normC k p.2.1 := by
        calc normA k g.1 ≤ C34I * normS k s1.1 := hg
          _ ≤ C34I * (cF⁻¹ * normC k p.2.1) := mul_le_mul_of_nonneg_left hs1 hC34I_pos.le
          _ = C34I * cF⁻¹ * normC k p.2.1 := by ring
      have hnn1 := normA_nonneg k p.1.1
      have hnn2 := normC_nonneg k p.2.1
      have hc_nn : 0 ≤ C34I * cF⁻¹ := by positivity
      nlinarith
    calc normS k (Ψ f).1 ≤ cF⁻¹ * normC k v.1 := hv
      _ ≤ cF⁻¹ * (C1I * (normA k p.1.1 + normA k g.1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ cF⁻¹ * (C1I * ((1 + C34I * cF⁻¹) * (normA k p.1.1 + normC k p.2.1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpg hC1I_pos.le) (by positivity)
      _ ≤ cF⁻¹ * (C1I * ((1 + C34I * cF⁻¹) * (C2F * normA k f.1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (by positivity)) hC1I_pos.le) (by positivity)
      _ = cF⁻¹ * C1I * (1 + C34I * cF⁻¹) * C2F * normA k f.1 := by ring

/-! ### Section 7: Extension to `H^k((0, 1))`, `B k`, and `OMA.solution` -/

private noncomputable def coordMap (k : ℕ) (f : SmoothIcc) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ k * (Ψ f).1 n

private lemma coordMap_add (k : ℕ) (f₁ f₂ : SmoothIcc) (n : ℕ) :
    coordMap k ⟨fun x => f₁.1 x + f₂.1 x, f₁.2.add f₂.2⟩ n =
      coordMap k f₁ n + coordMap k f₂ n := by
  simp only [coordMap, Ψ_add]; ring

private lemma coordMap_smul (k : ℕ) (c : ℝ) (f : SmoothIcc) (n : ℕ) :
    coordMap k ⟨fun x => c * f.1 x, contDiff_const.mul f.2⟩ n = c * coordMap k f n := by
  simp only [coordMap, Ψ_smul]; ring

private lemma coordMap_sq_le_normS (k : ℕ) (f : SmoothIcc) (n : ℕ) :
    (coordMap k f n) ^ 2 ≤ normS k (Ψ f).1 := by
  have h1 : (coordMap k f n) ^ 2 = ∑ m ∈ ({n} : Finset ℕ), (((m : ℝ) + 1) ^ k * (Ψ f).1 m) ^ 2 := by
    simp [coordMap]
  rw [h1]
  exact ((Ψ f).2 k).sum_le_tsum _ fun _ _ => sq_nonneg _

private lemma coordMap_sub_sq_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (f₁ f₂ : SmoothIcc) (n : ℕ),
      (coordMap k f₁ n - coordMap k f₂ n) ^ 2 ≤
        C * ‖smoothToSob k f₁.1 f₁.2 - smoothToSob k f₂.1 f₂.2‖ ^ 2 := by
  obtain ⟨_, _, C, hC_pos, hC⟩ := Ψ_bounds k
  refine ⟨C, hC_pos, fun f₁ f₂ n => ?_⟩
  let g : SmoothIcc := ⟨fun x => f₁.1 x + (-1 : ℝ) * f₂.1 x,
    f₁.2.add (contDiff_const.mul f₂.2)⟩
  have hcg : coordMap k g n = coordMap k f₁ n - coordMap k f₂ n := by
    have h1 := coordMap_add k f₁ ⟨fun x => (-1 : ℝ) * f₂.1 x, contDiff_const.mul f₂.2⟩ n
    have h2 := coordMap_smul k (-1 : ℝ) f₂ n
    linarith
  have hsg : smoothToSob k g.1 g.2 = smoothToSob k f₁.1 f₁.2 - smoothToSob k f₂.1 f₂.2 := by
    rw [smoothToSob_add k f₁.1 (fun x => (-1 : ℝ) * f₂.1 x) f₁.2 (contDiff_const.mul f₂.2),
      smoothToSob_smul k (-1 : ℝ) f₂.1 f₂.2, neg_one_smul, ← sub_eq_add_neg]
  calc (coordMap k f₁ n - coordMap k f₂ n) ^ 2 = (coordMap k g n) ^ 2 := by rw [hcg]
    _ ≤ normS k (Ψ g).1 := coordMap_sq_le_normS k g n
    _ ≤ C * normA k g.1 := (hC g).2
    _ = C * ‖smoothToSob k g.1 g.2‖ ^ 2 := by rw [normA_eq_norm_sq_smoothToSob]
    _ = C * ‖smoothToSob k f₁.1 f₁.2 - smoothToSob k f₂.1 f₂.2‖ ^ 2 := by rw [hsg]

private noncomputable def approxSeq (k : ℕ) (w : SobolevAmbient k) (hw : IsSobolev k w)
    (m : ℕ) : SmoothIcc :=
  let ex := exists_smooth_approx_sobolev k w hw (1 / ((m : ℝ) + 1)) (by positivity)
  ⟨ex.choose, ex.choose_spec.choose⟩

private lemma approxSeq_tendsto (k : ℕ) (w : SobolevAmbient k) (hw : IsSobolev k w) :
    Tendsto (fun m => smoothToSob k (approxSeq k w hw m).1 (approxSeq k w hw m).2)
      atTop (𝓝 w) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun m hm => ?_⟩
  have hex := exists_smooth_approx_sobolev k w hw (1 / ((m : ℝ) + 1)) (by positivity)
  have hspec := hex.choose_spec.choose_spec
  rw [dist_comm, dist_eq_norm]
  have hlt : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hmR : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    have h1 := (div_lt_iff₀ hε).mp hN
    nlinarith
  exact lt_trans hspec hlt

private noncomputable def tExt (k : ℕ) (w : SobolevAmbient k) (n : ℕ) : ℝ := by
  classical
  exact if hw : IsSobolev k w then limUnder atTop (fun m => coordMap k
    (approxSeq k w hw m) n) else 0

private lemma tExt_tendsto {k : ℕ} {w : SobolevAmbient k} (hw : IsSobolev k w)
    (f : ℕ → SmoothIcc)
    (hf : Tendsto (fun m => smoothToSob k (f m).1 (f m).2) atTop (𝓝 w)) (n : ℕ) :
    Tendsto (fun m => coordMap k (f m) n) atTop (𝓝 (tExt k w n)) := by
  obtain ⟨C, hC_pos, hC⟩ := coordMap_sub_sq_le k
  have hcauchy : ∀ g : ℕ → SmoothIcc,
      Tendsto (fun m => smoothToSob k (g m).1 (g m).2) atTop (𝓝 w) →
      CauchySeq (fun m => coordMap k (g m) n) := by
    intro g hg
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / (2 * (Real.sqrt C + 1))) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hdist : ‖smoothToSob k (g i).1 (g i).2 - smoothToSob k (g j).1 (g j).2‖ <
        ε / (Real.sqrt C + 1) := by
      have hi' := hN i hi
      have hj' := hN j hj
      rw [dist_eq_norm] at hi' hj'
      have htri : ‖smoothToSob k (g i).1 (g i).2 - smoothToSob k (g j).1 (g j).2‖ ≤
          ‖smoothToSob k (g i).1 (g i).2 - w‖ + ‖smoothToSob k (g j).1 (g j).2 - w‖ := by
        have := norm_sub_le (smoothToSob k (g i).1 (g i).2 - w) (smoothToSob k (g j).1 (g j).2 - w)
        simpa [sub_sub_sub_cancel_right] using this
      have hhalf : ε / (2 * (Real.sqrt C + 1)) + ε / (2 * (Real.sqrt C + 1)) =
          ε / (Real.sqrt C + 1) := by
        have hpos : Real.sqrt C + 1 ≠ 0 := by positivity
        field_simp [hpos]; ring
      linarith
    have hsq := hC (g i) (g j) n
    rw [Real.dist_eq]
    have habs : |coordMap k (g i) n - coordMap k (g j) n| ≤
        Real.sqrt C * ‖smoothToSob k (g i).1 (g i).2 - smoothToSob k (g j).1 (g j).2‖ := by
      have h1 : (coordMap k (g i) n - coordMap k (g j) n) ^ 2 ≤
          (Real.sqrt C * ‖smoothToSob k (g i).1 (g i).2 - smoothToSob k (g j).1 (g j).2‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC_pos.le]; exact hsq
      exact abs_le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hmul : Real.sqrt C * (ε / (Real.sqrt C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg C]
    have hlt2 : Real.sqrt C * ‖smoothToSob k (g i).1 (g i).2 - smoothToSob k (g j).1 (g j).2‖ <
        Real.sqrt C * (ε / (Real.sqrt C + 1)) :=
      mul_lt_mul_of_pos_left hdist (Real.sqrt_pos.mpr hC_pos)
    linarith
  obtain ⟨L,
    hL⟩ := cauchySeq_tendsto_of_complete (hcauchy (approxSeq k w hw) (approxSeq_tendsto k w hw))
  have htExt_eq : tExt k w n = L := by
    simp only [tExt, hw, ↓reduceDIte]
    exact hL.limUnder_eq
  rw [htExt_eq]
  have hdiff : Tendsto (fun m => coordMap k (f m) n - coordMap k (approxSeq k w hw m) n)
      atTop (𝓝 (0 : ℝ)) := by
    have hsub_t : Tendsto (fun m => ‖smoothToSob k (f m).1 (f m).2 -
        smoothToSob k (approxSeq k w hw m).1 (approxSeq k w hw m).2‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      have h1 := (hf.sub (approxSeq_tendsto k w hw)).norm.pow 2
      simpa using h1
    have hsq_t : Tendsto (fun m => (coordMap k (f m) n - coordMap k (approxSeq k w hw m) n) ^ 2)
        atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun m => hC (f m) (approxSeq k w hw m) n)
        (by simpa using hsub_t.const_mul C)
    rw [Metric.tendsto_atTop] at hsq_t ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq_t (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm => ?_⟩
    have hm' := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hm'
    rw [Real.dist_eq, sub_zero]
    exact (sq_lt_sq.mp hm').trans_eq (abs_of_pos hε)
  have hadd := hdiff.add hL
  simpa using hadd

private lemma tExt_smooth (k : ℕ) (f : SmoothIcc) (n : ℕ) :
    tExt k (smoothToSob k f.1 f.2) n = coordMap k f n :=
  tendsto_nhds_unique
    (tExt_tendsto (isSobolev_smoothToSob k f.1 f.2) (fun _ => f) tendsto_const_nhds n)
    tendsto_const_nhds

private lemma tExt_add {k : ℕ} {u v : SobolevAmbient k}
    (hu : IsSobolev k u) (hv : IsSobolev k v) (n : ℕ) :
    tExt k (u + v) n = tExt k u n + tExt k v n := by
  let fu := approxSeq k u hu
  let fv := approxSeq k v hv
  let fuv : ℕ → SmoothIcc := fun m => ⟨fun x => (fu m).1 x + (fv m).1 x, (fu m).2.add (fv m).2⟩
  have htu : Tendsto (fun m => smoothToSob k (fuv m).1 (fuv m).2) atTop (𝓝 (u + v)) := by
    have heq : (fun m => smoothToSob k (fuv m).1 (fuv m).2) =
        fun m => smoothToSob k (fu m).1 (fu m).2 + smoothToSob k (fv m).1 (fv m).2 :=
      funext fun m => smoothToSob_add k _ _ (fu m).2 (fv m).2
    rw [heq]
    exact (approxSeq_tendsto k u hu).add (approxSeq_tendsto k v hv)
  have h1 := tExt_tendsto (isSobolev_add hu hv) fuv htu n
  have h2 := (tExt_tendsto hu fu (approxSeq_tendsto k u hu) n).add
    (tExt_tendsto hv fv (approxSeq_tendsto k v hv) n)
  have hcongr : (fun m => coordMap k (fuv m) n) =
      fun m => coordMap k (fu m) n + coordMap k (fv m) n := funext fun m => coordMap_add k _ _ n
  rw [hcongr] at h1
  exact tendsto_nhds_unique h1 h2

private lemma tExt_smul {k : ℕ} (c : ℝ) {u : SobolevAmbient k} (hu : IsSobolev k u) (n : ℕ) :
    tExt k (c • u) n = c * tExt k u n := by
  let fu := approxSeq k u hu
  let cfu : ℕ → SmoothIcc := fun m => ⟨fun x => c * (fu m).1 x, contDiff_const.mul (fu m).2⟩
  have htc : Tendsto (fun m => smoothToSob k (cfu m).1 (cfu m).2) atTop (𝓝 (c • u)) := by
    have heq : (fun m => smoothToSob k (cfu m).1 (cfu m).2) =
        fun m => c • smoothToSob k (fu m).1 (fu m).2 :=
      funext fun m => smoothToSob_smul k c _ (fu m).2
    rw [heq]; exact (approxSeq_tendsto k u hu).const_smul c
  have h1 := tExt_tendsto (isSobolev_smul c hu) cfu htc n
  have h2 := (tExt_tendsto hu fu (approxSeq_tendsto k u hu) n).const_mul c
  have hcongr : (fun m => coordMap k (cfu m) n) = fun m => c * coordMap k (fu m) n :=
    funext fun m => coordMap_smul k c _ n
  rw [hcongr] at h1
  exact tendsto_nhds_unique h1 h2

private lemma tExt_sub {k : ℕ} {u v : SobolevAmbient k}
    (hu : IsSobolev k u) (hv : IsSobolev k v) (n : ℕ) :
    tExt k (u - v) n = tExt k u n - tExt k v n := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, tExt_add hu (isSobolev_smul (-1) hv),
    tExt_smul (-1) hv]; ring

private lemma tExt_summable_and_equiv (k : ℕ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ w : SobolevAmbient k, IsSobolev k w →
      Summable (fun n : ℕ => (tExt k w n) ^ 2) ∧
      c * ‖w‖ ^ 2 ≤ ∑' n : ℕ, (tExt k w n) ^ 2 ∧
      ∑' n : ℕ, (tExt k w n) ^ 2 ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨c0, hc0_pos, C0, hC0_pos, hΨ⟩ := Ψ_bounds k
  have hupper : ∀ w : SobolevAmbient k, IsSobolev k w →
      Summable (fun n : ℕ => (tExt k w n) ^ 2) ∧ ∑' n : ℕ, (tExt k w n) ^ 2 ≤ C0 * ‖w‖ ^ 2 := by
    intro w hw
    let f := approxSeq k w hw
    have hf := approxSeq_tendsto k w hw
    have hrange : ∀ N : ℕ, ∑ n ∈ Finset.range N, (tExt k w n) ^ 2 ≤ C0 * ‖w‖ ^ 2 := by
      intro N
      have hL : Tendsto (fun m => ∑ n ∈ Finset.range N, (coordMap k (f m) n) ^ 2)
          atTop (𝓝 (∑ n ∈ Finset.range N, (tExt k w n) ^ 2)) :=
        tendsto_finsetSum _ fun n _ => (tExt_tendsto hw f hf n).pow 2
      have hR : Tendsto (fun m => C0 * ‖smoothToSob k (f m).1 (f m).2‖ ^ 2)
          atTop (𝓝 (C0 * ‖w‖ ^ 2)) := (hf.norm.pow 2).const_mul C0
      refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun m => ?_)
      calc ∑ n ∈ Finset.range N, (coordMap k (f m) n) ^ 2
          ≤ normS k (Ψ (f m)).1 := ((Ψ (f m)).2 k).sum_le_tsum _ fun _ _ => sq_nonneg _
        _ ≤ C0 * normA k (f m).1 := (hΨ (f m)).2
        _ = C0 * ‖smoothToSob k (f m).1 (f m).2‖ ^ 2 := by rw [normA_eq_norm_sq_smoothToSob]
    exact ⟨summable_of_sum_range_le (fun _ => sq_nonneg _) hrange,
      Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hrange⟩
  refine ⟨c0 / 2, by positivity, C0, hC0_pos, fun w hw => ?_⟩
  obtain ⟨hsum_w, hup_w⟩ := hupper w hw
  refine ⟨hsum_w, ?_, hup_w⟩
  let f := approxSeq k w hw
  have hf := approxSeq_tendsto k w hw
  have hstep : ∀ m : ℕ,
      c0 * ‖smoothToSob k (f m).1 (f m).2‖ ^ 2 ≤
        2 * (∑' n : ℕ, (tExt k w n) ^ 2) +
        2 * C0 * ‖w - smoothToSob k (f m).1 (f m).2‖ ^ 2 := by
    intro m
    have hsm := isSobolev_smoothToSob k (f m).1 (f m).2
    have hdiff := hupper (w - smoothToSob k (f m).1 (f m).2) (isSobolev_sub hw hsm)
    have hdiff_eq : (fun n : ℕ => (tExt k (w - smoothToSob k (f m).1 (f m).2) n) ^ 2) =
        fun n => (tExt k w n - coordMap k (f m) n) ^ 2 := by
      ext n; rw [tExt_sub hw hsm, tExt_smooth]
    rw [hdiff_eq] at hdiff
    have hpt : ∀ n : ℕ, (coordMap k (f m) n) ^ 2 ≤
        2 * (tExt k w n) ^ 2 + 2 * (tExt k w n - coordMap k (f m) n) ^ 2 := fun n => by
      nlinarith [sq_nonneg (2 * tExt k w n - coordMap k (f m) n)]
    have hsum_rhs : Summable (fun n : ℕ =>
        2 * (tExt k w n) ^ 2 + 2 * (tExt k w n - coordMap k (f m) n) ^ 2) :=
      (hsum_w.mul_left 2).add (hdiff.1.mul_left 2)
    calc c0 * ‖smoothToSob k (f m).1 (f m).2‖ ^ 2
        = c0 * normA k (f m).1 := by rw [normA_eq_norm_sq_smoothToSob]
      _ ≤ normS k (Ψ (f m)).1 := (hΨ (f m)).1
      _ ≤ ∑' n : ℕ, (2 * (tExt k w n) ^ 2 + 2 * (tExt k w n - coordMap k (f m) n) ^ 2) :=
          ((Ψ (f m)).2 k).tsum_le_tsum hpt hsum_rhs
      _ = 2 * (∑' n : ℕ, (tExt k w n) ^ 2) +
            2 * (∑' n : ℕ, (tExt k w n - coordMap k (f m) n) ^ 2) := by
          rw [Summable.tsum_add (hsum_w.mul_left 2) (hdiff.1.mul_left 2), tsum_mul_left,
            tsum_mul_left]
      _ ≤ 2 * (∑' n : ℕ, (tExt k w n) ^ 2) + 2 * (C0 * ‖w - smoothToSob k (f m).1 (f m).2‖ ^ 2) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hdiff.2 (by norm_num : (0 : ℝ) ≤ 2))
      _ = 2 * (∑' n : ℕ, (tExt k w n) ^ 2) + 2 * C0 * ‖w - smoothToSob k (f m).1 (f m).2‖ ^ 2 := by
          ring
  have hL : Tendsto (fun m => c0 * ‖smoothToSob k (f m).1 (f m).2‖ ^ 2)
      atTop (𝓝 (c0 * ‖w‖ ^ 2)) := (hf.norm.pow 2).const_mul c0
  have hR : Tendsto (fun m => 2 * (∑' n : ℕ, (tExt k w n) ^ 2) +
      2 * C0 * ‖w - smoothToSob k (f m).1 (f m).2‖ ^ 2)
      atTop (𝓝 (2 * (∑' n : ℕ, (tExt k w n) ^ 2))) := by
    have herr : Tendsto (fun m => 2 * C0 * ‖w - smoothToSob k (f m).1 (f m).2‖ ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
      have h1 := (((tendsto_const_nhds (x := w)).sub hf).norm.pow 2).const_mul (2 * C0)
      simpa using h1
    simpa using (tendsto_const_nhds (x := 2 * (∑' n : ℕ, (tExt k w n) ^ 2))).add herr
  have hlim := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hstep)
  linarith

private noncomputable def equivB (k : ℕ) (u v : SobolevAmbient k) : ℝ :=
  ∑' n : ℕ, tExt k u n * tExt k v n

private lemma summable_tExt_mul {k : ℕ} {u v : SobolevAmbient k}
    (hu : IsSobolev k u) (hv : IsSobolev k v) :
    Summable (fun n : ℕ => tExt k u n * tExt k v n) := by
  obtain ⟨_, _, _, _, heq⟩ := tExt_summable_and_equiv k
  have hsum_abs : Summable (fun n : ℕ => |tExt k u n * tExt k v n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      ((((heq u hu).1).add ((heq v hv).1)).mul_left (1 / 2))
    rw [abs_mul]
    nlinarith [sq_nonneg (|tExt k u n| - |tExt k v n|), sq_abs (tExt k u n), sq_abs (tExt k v n)]
  exact hsum_abs.of_abs

private lemma isEquivSobolevInner_equivB (k : ℕ) : IsEquivSobolevInner k (equivB k) := by
  obtain ⟨c, hc_pos, C, _, heq⟩ := tExt_summable_and_equiv k
  refine ⟨?_, ?_, ?_, ⟨c, C, hc_pos, ?_⟩⟩
  · intro u v _ _
    simp only [equivB, mul_comm]
  · intro u v w hu hv hw
    simp only [equivB]
    have hfn : (fun n => tExt k (u + v) n * tExt k w n) =
        fun n => tExt k u n * tExt k w n + tExt k v n * tExt k w n := by
      ext n; rw [tExt_add hu hv]; ring
    rw [hfn]
    exact Summable.tsum_add (summable_tExt_mul hu hw) (summable_tExt_mul hv hw)
  · intro a u v hu _
    simp only [equivB]
    have hfn : (fun n => tExt k (a • u) n * tExt k v n) =
        fun n => a * (tExt k u n * tExt k v n) := by
      ext n; rw [tExt_smul a hu]; ring
    rw [hfn, tsum_mul_left]
  · intro u hu
    have hsq : equivB k u u = ∑' n : ℕ, (tExt k u n) ^ 2 := by
      simp only [equivB, sq]
    rw [hsq]
    exact (heq u hu).2

private def eSeq (i : ℕ) : RapidSeq :=
  ⟨fun n => if n = i then 1 else 0, fun k => by
    refine summable_of_ne_finset_zero (s := ({i} : Finset ℕ)) fun n hn => ?_
    have hne : n ≠ i := by simpa using hn
    simp [hne]⟩

private noncomputable def basisF (i : ℕ) : ℝ → ℝ := (Φ (eSeq i)).1

private noncomputable def basisU (k i : ℕ) : SobolevAmbient k :=
  smoothToSob k (basisF i) (Φ (eSeq i)).2

private lemma tExt_basisU (k i n : ℕ) :
    tExt k (basisU k i) n = if n = i then ((i : ℝ) + 1) ^ k else 0 := by
  change tExt k (smoothToSob k (Φ (eSeq i)).1 (Φ (eSeq i)).2) n = _
  rw [tExt_smooth]
  simp only [coordMap, Ψ_Φ, eSeq]
  by_cases h : n = i
  · subst h; simp
  · simp [h]

private lemma isSobolev_basisU (k i : ℕ) : IsSobolev k (basisU k i) :=
  isSobolev_smoothToSob k (basisF i) (Φ (eSeq i)).2

private lemma isSobolev_finset_sum {k : ℕ} (s : Finset ℕ) (a : ℕ → ℝ) :
    IsSobolev k (∑ i ∈ s, a i • basisU k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : SobolevAmbient k) = (0 : ℝ) • basisU k 0 by simp]
    exact isSobolev_smul 0 (isSobolev_basisU k 0)
  | insert i s hni ih =>
    rw [Finset.sum_insert hni]
    exact isSobolev_add (isSobolev_smul (a i) (isSobolev_basisU k i)) ih

private lemma tExt_finset_sum_basisU (k : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) :
    tExt k (∑ i ∈ s, a i • basisU k i) n =
      if n ∈ s then a n * ((n : ℝ) + 1) ^ k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, ↓reduceIte]
    have h0 : (0 : SobolevAmbient k) = (0 : ℝ) • basisU k 0 := by simp
    rw [h0, tExt_smul 0 (isSobolev_basisU k 0), zero_mul]
  | insert i s hni ih =>
    rw [Finset.sum_insert hni,
      tExt_add (isSobolev_smul (a i) (isSobolev_basisU k i)) (isSobolev_finset_sum s a),
      tExt_smul (a i) (isSobolev_basisU k i), tExt_basisU, ih]
    by_cases hni_eq : n = i
    · subst hni_eq; simp [hni]
    · simp [hni_eq, Finset.mem_insert]

private lemma part1_affirmative :
    ∃ (f : ℕ → ℝ → ℝ) (u : ∀ k : ℕ, ℕ → SobolevAmbient k)
        (B : ∀ k : ℕ, SobolevAmbient k → SobolevAmbient k → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ k n, IsSobolev k (u k n) ∧ RepresentsSmooth k (f n) (u k n)) ∧
      (∀ k, IsEquivSobolevInner k (B k)) ∧
      (∀ k i j, i ≠ j → B k (u k i) (u k j) = 0) ∧
      (∀ k n, 0 < B k (u k n) (u k n)) ∧
      (∀ k, HasDenseSpan k (u k)) := by
  refine ⟨basisF, basisU, equivB, fun n => (Φ (eSeq n)).2,
    fun k n => ⟨isSobolev_smoothToSob k _ _, representsSmooth_smoothToSob k _ _⟩,
    isEquivSobolevInner_equivB, ?_, ?_, ?_⟩
  · intro k i j hij
    unfold equivB
    have h0 : (fun n : ℕ => tExt k (basisU k i) n * tExt k (basisU k j) n) = fun _ => (0 : ℝ) := by
      ext n; rw [tExt_basisU, tExt_basisU]
      by_cases hni : n = i
      · subst hni; simp [hij]
      · simp [hni]
    rw [h0, tsum_zero]
  · intro k i
    unfold equivB
    rw [tsum_eq_single i (fun n hne => by rw [tExt_basisU, if_neg hne, zero_mul])]
    rw [tExt_basisU, if_pos rfl]
    positivity
  · intro k w hw ε hε
    obtain ⟨c, hc_pos, _, _, heq⟩ := tExt_summable_and_equiv k
    have hsum_w : Summable (fun n : ℕ => (tExt k w n) ^ 2) := (heq w hw).1
    have htend : Tendsto (fun N : ℕ =>
        (∑' n : ℕ, (tExt k w n) ^ 2) - ∑ n ∈ Finset.range N, (tExt k w n) ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
      have h1 := (tendsto_const_nhds (x := ∑' n : ℕ, (tExt k w n) ^ 2)).sub
        hsum_w.hasSum.tendsto_sum_nat
      simpa using h1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (c * ε ^ 2) (by positivity)
    let a : ℕ → ℝ := fun i => tExt k w i / ((i : ℝ) + 1) ^ k
    refine ⟨Finset.range N, a, ?_⟩
    let S := ∑ i ∈ Finset.range N, a i • basisU k i
    have hS : IsSobolev k S := isSobolev_finset_sum (Finset.range N) a
    have hdiff_eq : ∀ n : ℕ, (tExt k (w - S) n) ^ 2 =
        if n < N then 0 else (tExt k w n) ^ 2 := by
      intro n
      rw [tExt_sub hw hS, tExt_finset_sum_basisU]
      by_cases hn : n < N
      · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
        have hpos : ((n : ℝ) + 1) ^ k ≠ 0 := by positivity
        simp only [hmem, ↓reduceIte, hn, a]
        rw [div_mul_cancel₀ _ hpos, sub_self]; norm_num
      · have hnot : n ∉ Finset.range N := by simpa using hn
        simp [hnot, hn]
    have htail_eq : ∑' n : ℕ, (tExt k (w - S) n) ^ 2 =
        (∑' n : ℕ, (tExt k w n) ^ 2) - ∑ n ∈ Finset.range N, (tExt k w n) ^ 2 := by
      have hsum_head : Summable (fun n : ℕ => if n < N then (tExt k w n) ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
          rw [if_neg (by simpa using hn)]
      have hsum_tail : Summable (fun n : ℕ => if n < N then 0 else (tExt k w n) ^ 2) := by
        simpa [hdiff_eq] using (heq (w - S) (isSobolev_sub hw hS)).1
      have hsplit : (fun n : ℕ => (tExt k w n) ^ 2) =
          fun n => (if n < N then (tExt k w n) ^ 2 else 0) +
            (if n < N then 0 else (tExt k w n) ^ 2) := by
        ext n; by_cases hn : n < N <;> simp [hn]
      have hhead : ∑' n : ℕ, (if n < N then (tExt k w n) ^ 2 else 0) =
          ∑ n ∈ Finset.range N, (tExt k w n) ^ 2 := by
        rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by rw [if_neg (by simpa using hn)])]
        exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
      have hadd := Summable.tsum_add hsum_head hsum_tail
      rw [← hsplit, hhead] at hadd
      simp_rw [hdiff_eq]
      linarith
    have htail_lt : ∑' n : ℕ, (tExt k (w - S) n) ^ 2 < c * ε ^ 2 := by
      have hm := hN N (le_refl N)
      rw [Real.dist_eq, sub_zero] at hm
      have hnn : 0 ≤ (∑' n : ℕ, (tExt k w n) ^ 2) - ∑ n ∈ Finset.range N, (tExt k w n) ^ 2 := by
        rw [← htail_eq]; exact tsum_nonneg fun _ => sq_nonneg _
      rw [abs_of_nonneg hnn] at hm
      rwa [htail_eq]
    have hnorm_sq : c * ‖w - S‖ ^ 2 < c * ε ^ 2 :=
      lt_of_le_of_lt (heq (w - S) (isSobolev_sub hw hS)).2.1 htail_lt
    have hsq_lt : ‖w - S‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hnorm_sq hc_pos.le
    have habs := sq_lt_sq.mp hsq_lt
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε] at habs

private lemma main_solution :
    (∃ (f : ℕ → ℝ → ℝ) (u : ∀ k : ℕ, ℕ → SobolevAmbient k)
        (B : ∀ k : ℕ, SobolevAmbient k → SobolevAmbient k → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ k n, IsSobolev k (u k n) ∧ RepresentsSmooth k (f n) (u k n)) ∧
      (∀ k, IsEquivSobolevInner k (B k)) ∧
      (∀ k i j, i ≠ j → B k (u k i) (u k j) = 0) ∧
      (∀ k n, 0 < B k (u k n) (u k n)) ∧
      (∀ k, HasDenseSpan k (u k))) ∧
    (¬ ∃ (ι : Type) (f : ι → ℝ → ℝ) (u : ∀ k : ℕ, ι → SobolevAmbient k),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
      (∀ k i, IsSobolev k (u k i) ∧ RepresentsSmooth k (f i) (u k i)) ∧
      (∀ k i j, i ≠ j → inner ℝ (u k i) (u k j) = 0) ∧
      (∀ k, HasDenseSpan k (u k))) :=
  ⟨part1_affirmative, part2_negative⟩

end Work200670

theorem OMA.solution : type_of% @OMA.S_mo_200670.main :=
  Work200670.main_solution
