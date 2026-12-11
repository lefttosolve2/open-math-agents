import OMAStatements.S_mo_146057
import Mathlib

open Filter MeasureTheory Set Topology

namespace OMA.P_mo_146057

open OMA.S_mo_146057

noncomputable section

abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Basic constants and radial `rpow` integrability -/

lemma fracConst_pos {N : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < fracConst N α := by
  unfold fracConst
  have h1 : 0 < (4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have h2 : 0 < Real.Gamma ((N : ℝ) / 2 + α) :=
    Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h4 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  positivity

lemma integrableOn_ball_norm_rpow {N : ℕ} (hN : 1 ≤ N) {α R : ℝ} (hα : α < (N : ℝ)) :
    IntegrableOn (fun z : Euc N => ‖z‖ ^ (-α)) (Metric.ball 0 R) := by
  have hd : 1 ≤ Module.finrank ℝ (Euc N) := by simpa using hN
  have hα' : α < (Module.finrank ℝ (Euc N) : ℝ) := by simpa using hα
  refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (C := 1) hd hα' ?_ ?_
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul]
  · exact (Measurable.pow_const continuous_norm.measurable (-α)).aestronglyMeasurable

lemma integrableOn_compl_ball_norm_rpow {N : ℕ} {α R : ℝ}
    (hα : (N : ℝ) < α) (hR : 0 < R) :
    IntegrableOn (fun z : Euc N => ‖z‖ ^ (-α)) (Metric.ball 0 R)ᶜ := by
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg N) hα
  have hint : Integrable (fun z : Euc N => (1 + ‖z‖) ^ (-α)) := by
    refine integrable_one_add_norm ?_
    simpa using hα
  refine (hint.const_mul ((R⁻¹ + 1) ^ α)).integrableOn.mono' ?_ ?_
  · exact (Measurable.pow_const continuous_norm.measurable (-α)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_ball.compl).2 (Eventually.of_forall fun z hz => ?_)
    have hzR : R ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1 : 1 + ‖z‖ ≤ (R⁻¹ + 1) * ‖z‖ := by
      have : 1 ≤ R⁻¹ * ‖z‖ := by
        rw [inv_mul_eq_div, one_le_div hR]; exact hzR
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    have h2 : ((R⁻¹ + 1) * ‖z‖) ^ (-α) ≤ (1 + ‖z‖) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [Real.mul_rpow (by positivity) (norm_nonneg z)] at h2
    have h3 : 0 < (R⁻¹ + 1) ^ α := Real.rpow_pos_of_pos (by positivity) α
    have h4 : (R⁻¹ + 1) ^ α * ((R⁻¹ + 1) ^ (-α) * ‖z‖ ^ (-α)) = ‖z‖ ^ (-α) := by
      rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
    calc ‖z‖ ^ (-α)
        = (R⁻¹ + 1) ^ α * ((R⁻¹ + 1) ^ (-α) * ‖z‖ ^ (-α)) := h4.symm
      _ ≤ (R⁻¹ + 1) ^ α * (1 + ‖z‖) ^ (-α) :=
        mul_le_mul_of_nonneg_left h2 h3.le

lemma setIntegral_ball_norm_rpow_eq {N : ℕ} {α R : ℝ} (hR : 0 < R) :
    ∫ z in Metric.ball (0 : Euc N) R, ‖z‖ ^ (-α) =
      R ^ ((N : ℝ) - α) * ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-α) := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euc N))
    ((Metric.ball (0 : Euc N) R).indicator (fun z => ‖z‖ ^ (-α))) R (hR := hR.le)
  have hfin : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
  rw [hfin, smul_eq_mul] at hcomp
  have hinv : R ^ N * (∫ w : Euc N,
      (Metric.ball (0 : Euc N) R).indicator (fun z => ‖z‖ ^ (-α)) (R • w)) =
      ∫ z : Euc N, (Metric.ball (0 : Euc N) R).indicator (fun z => ‖z‖ ^ (-α)) z := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hR.ne'), one_mul]
  rw [← hinv]
  have hfun : (fun w : Euc N =>
      (Metric.ball (0 : Euc N) R).indicator (fun z => ‖z‖ ^ (-α)) (R • w)) =
      fun w => R ^ (-α) * (Metric.ball (0 : Euc N) 1).indicator (fun z => ‖z‖ ^ (-α)) w := by
    ext w
    by_cases hw : w ∈ Metric.ball (0 : Euc N) 1
    · have hRw : R • w ∈ Metric.ball (0 : Euc N) R := by
        simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le] at hw ⊢
        nlinarith
      simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hRw, norm_smul,
        Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg w)]
    · have hRw : R • w ∉ Metric.ball (0 : Euc N) R := by
        simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le] at hw ⊢
        nlinarith
      simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hRw]
  rw [hfun, integral_const_mul, ← mul_assoc, ← Real.rpow_natCast R N, ← Real.rpow_add hR,
    sub_eq_add_neg]

lemma setIntegral_compl_ball_norm_rpow_eq {N : ℕ} {α R : ℝ} (hR : 0 < R) :
    ∫ z in (Metric.ball (0 : Euc N) R)ᶜ, ‖z‖ ^ (-α) =
      R ^ ((N : ℝ) - α) * ∫ w in (Metric.ball (0 : Euc N) 1)ᶜ, ‖w‖ ^ (-α) := by
  rw [← integral_indicator measurableSet_ball.compl,
    ← integral_indicator measurableSet_ball.compl]
  have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euc N))
    ((Metric.ball (0 : Euc N) R)ᶜ.indicator (fun z => ‖z‖ ^ (-α))) R (hR := hR.le)
  have hfin : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
  rw [hfin, smul_eq_mul] at hcomp
  have hinv : R ^ N * (∫ w : Euc N,
      (Metric.ball (0 : Euc N) R)ᶜ.indicator (fun z => ‖z‖ ^ (-α)) (R • w)) =
      ∫ z : Euc N, (Metric.ball (0 : Euc N) R)ᶜ.indicator (fun z => ‖z‖ ^ (-α)) z := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hR.ne'), one_mul]
  rw [← hinv]
  have hfun : (fun w : Euc N =>
      (Metric.ball (0 : Euc N) R)ᶜ.indicator (fun z => ‖z‖ ^ (-α)) (R • w)) =
      fun w => R ^ (-α) * (Metric.ball (0 : Euc N) 1)ᶜ.indicator (fun z => ‖z‖ ^ (-α)) w := by
    ext w
    by_cases hw : w ∈ (Metric.ball (0 : Euc N) 1)ᶜ
    · have hRw : R • w ∈ (Metric.ball (0 : Euc N) R)ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg hR.le] at hw ⊢
        nlinarith
      simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hRw, norm_smul,
        Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg w)]
    · have hRw : R • w ∉ (Metric.ball (0 : Euc N) R)ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg hR.le] at hw ⊢
        push Not at hw ⊢
        nlinarith
      simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hRw]
  rw [hfun, integral_const_mul, ← mul_assoc, ← Real.rpow_natCast R N, ← Real.rpow_add hR,
    sub_eq_add_neg]

/-! ### Section 2: `negLaplacian` and `fracLapHalfStep` core properties -/

lemma nat_le_top_enat (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

lemma two_le_add_two_enat (k : ℕ) : (2 : WithTop ℕ∞) ≤ (((k + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (by exact_mod_cast (by omega : 2 ≤ k + 2))

lemma contDiff_of_top_nat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (n : ℕ) f :=
  hf.of_le (nat_le_top_enat n)

lemma norm_fderiv_fderiv_eq {N : ℕ} (f : Euc N → ℝ) (x : Euc N) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ f)),
    norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]

lemma norm_fderiv_fderiv_const_mul {N : ℕ} (c : ℝ) {u : Euc N → ℝ}
    (hu : ContDiff ℝ 2 u) (x : Euc N) :
    ‖fderiv ℝ (fderiv ℝ (fun y => c * u y)) x‖ = |c| * ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  rw [norm_fderiv_fderiv_eq, norm_fderiv_fderiv_eq]
  change ‖iteratedFDeriv ℝ 2 (fun y => c • u y) x‖ = _
  rw [iteratedFDeriv_const_smul_apply' (a := c) hu.contDiffAt, norm_smul, Real.norm_eq_abs]

lemma hasDerivAt_line {N : ℕ} {u : Euc N → ℝ} (hu : Differentiable ℝ u) (x v : Euc N) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => u (x + τ • v)) (fderiv ℝ u (x + t • v) v) t := by
  have h1 : HasDerivAt (fun τ : ℝ => x + τ • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add x
  exact (hu (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1

lemma hasDerivAt_line_deriv {N : ℕ} {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u) (x v : Euc N) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => fderiv ℝ u (x + τ • v) v)
      (fderiv ℝ (fderiv ℝ u) (x + t • v) v v) t := by
  have hfd : Differentiable ℝ (fderiv ℝ u) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiable (by simp)
  have h1 : HasDerivAt (fun τ : ℝ => x + τ • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add x
  have h2 : HasDerivAt (fun τ : ℝ => fderiv ℝ u (x + τ • v))
      (fderiv ℝ (fderiv ℝ u) (x + t • v) v) t :=
    (hfd (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h2

lemma negLaplacian_eq_sum_fderiv {N : ℕ} {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u) (x : Euc N) :
    negLaplacian u x =
      - ∑ i : Fin N, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := by
  unfold negLaplacian
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have h1 : (fun t : ℝ => deriv (fun τ : ℝ => u (x + τ • EuclideanSpace.single i 1)) t) =
      fun t : ℝ => fderiv ℝ u (x + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    ext t
    exact (hasDerivAt_line hd x (EuclideanSpace.single i 1) t).deriv
  rw [h1]
  have h2 := (hasDerivAt_line_deriv hu x (EuclideanSpace.single i 1) 0).deriv
  simpa using h2

lemma fderiv_apply_eq_fderiv_fderiv {N : ℕ} {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u)
    (v x : Euc N) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x v = fderiv ℝ (fderiv ℝ u) x v v := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x
  have hcomp : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ u y))
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd.hasFDerivAt
  exact congr_arg (fun L => L v) hcomp.fderiv

lemma negLaplacian_eq_neg_sum_comp {N : ℕ} {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u) :
    negLaplacian u = fun x => - ∑ i : Fin N,
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘
          fderiv ℝ u) x) := by
  ext x
  rw [negLaplacian_eq_sum_fderiv hu x]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (fderiv_apply_eq_fderiv_fderiv hu (EuclideanSpace.single i 1) x).symm

lemma contDiff_negLaplacian_nat {N : ℕ} {k : ℕ} {u : Euc N → ℝ}
    (hu : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞) u) : ContDiff ℝ (k : ℕ) (negLaplacian u) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (two_le_add_two_enat k)
  rw [negLaplacian_eq_neg_sum_comp hu2]
  have hfd1 : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (fderiv ℝ u) :=
    hu.fderiv_right (by exact_mod_cast (le_refl (k + 2)))
  refine ContDiff.neg (ContDiff.sum fun i _ => ?_)
  set L := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have hg : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (L ∘ fderiv ℝ u) := L.contDiff.comp hfd1
  have hfdg : ContDiff ℝ (k : ℕ) (fderiv ℝ (L ∘ fderiv ℝ u)) :=
    hg.fderiv_right (by exact_mod_cast (le_refl (k + 1)))
  exact L.contDiff.comp hfdg

lemma contDiff_negLaplacian_iterate_nat {N : ℕ} (m k : ℕ) {u : Euc N → ℝ}
    (hu : ContDiff ℝ ((k + 2 * m : ℕ) : ℕ∞) u) :
    ContDiff ℝ (k : ℕ) (negLaplacian^[m] u) := by
  induction m generalizing k with
  | zero => simpa using hu
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have heq : (k + 2) + 2 * m = k + 2 * (m + 1) := by omega
    refine contDiff_negLaplacian_nat (ih (k + 2) ?_)
    rwa [heq]

lemma norm_apply_le {N : ℕ} (v : Euc N) :
    ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => by
    change ‖L v‖ ≤ ‖v‖ * ‖L‖
    rw [mul_comm]; exact L.le_opNorm v

lemma norm_iteratedFDeriv_negLaplacian_le {N : ℕ} {k : ℕ} {u : Euc N → ℝ}
    (hu : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞) u) (x : Euc N) :
    ‖iteratedFDeriv ℝ k (negLaplacian u) x‖ ≤
      (N : ℝ) * ‖iteratedFDeriv ℝ (k + 2) u x‖ := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (two_le_add_two_enat k)
  have hfd1 : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (fderiv ℝ u) :=
    hu.fderiv_right (by exact_mod_cast (le_refl (k + 2)))
  rw [negLaplacian_eq_neg_sum_comp hu2]
  set term : Fin N → Euc N → ℝ := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘
      fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ u)
  have hterm_cd : ∀ i : Fin N, ContDiff ℝ (k : ℕ) (term i) := by
    intro i
    set L := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    exact L.contDiff.comp ((L.contDiff.comp hfd1).fderiv_right (by exact_mod_cast le_rfl))
  have hneg : iteratedFDeriv ℝ k (fun y => - ∑ i : Fin N, term i y) x =
      - iteratedFDeriv ℝ k (fun y => ∑ i : Fin N, term i y) x :=
    iteratedFDeriv_neg_apply
  change ‖iteratedFDeriv ℝ k (fun y => - ∑ i : Fin N, term i y) x‖ ≤ _
  rw [hneg, norm_neg]
  have hsum : iteratedFDeriv ℝ k (fun y => ∑ i : Fin N, term i y) x =
      ∑ i : Fin N, iteratedFDeriv ℝ k (term i) x := by
    have := congr_fun (iteratedFDeriv_sum (u := Finset.univ) (f := term) (i := k)
      (fun i _ => hterm_cd i)) x
    simpa using this
  rw [hsum]
  calc ‖∑ i : Fin N, iteratedFDeriv ℝ k (term i) x‖
      ≤ ∑ i : Fin N, ‖iteratedFDeriv ℝ k (term i) x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖iteratedFDeriv ℝ (k + 2) u x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        set e := EuclideanSpace.single i (1 : ℝ)
        set L := ContinuousLinearMap.apply ℝ ℝ e
        have hL_norm : ‖L‖ ≤ 1 := by
          have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
          linarith [norm_apply_le e]
        have hg : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (L ∘ fderiv ℝ u) := L.contDiff.comp hfd1
        have hfdg : ContDiff ℝ (k : ℕ) (fderiv ℝ (L ∘ fderiv ℝ u)) :=
          hg.fderiv_right (by exact_mod_cast le_rfl)
        have h1 := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ (L ∘ fderiv ℝ u)) (x := x)
          (N := (k : ℕ)) hfdg.contDiffAt le_rfl
        have h2 := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ u) (x := x)
          (N := ((k + 1 : ℕ) : ℕ∞)) hfd1.contDiffAt le_rfl
        rw [norm_iteratedFDeriv_fderiv] at h1 h2
        have h3 : ‖iteratedFDeriv ℝ k (term i) x‖ ≤ ‖L‖ * (‖L‖ * ‖iteratedFDeriv ℝ (k + 2) u x‖) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg L))
        have hL2 : ‖L‖ * ‖L‖ ≤ 1 := by nlinarith [norm_nonneg L]
        calc ‖iteratedFDeriv ℝ k (term i) x‖
            ≤ (‖L‖ * ‖L‖) * ‖iteratedFDeriv ℝ (k + 2) u x‖ := by linarith
          _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 2) u x‖ :=
              mul_le_mul_of_nonneg_right hL2 (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ (k + 2) u x‖ := one_mul _
    _ = (N : ℝ) * ‖iteratedFDeriv ℝ (k + 2) u x‖ := by simp

lemma norm_iteratedFDeriv_negLaplacian_iterate_le {N : ℕ} (m k : ℕ) {u : Euc N → ℝ}
    (hu : ContDiff ℝ ((k + 2 * m : ℕ) : ℕ∞) u) (x : Euc N) :
    ‖iteratedFDeriv ℝ k (negLaplacian^[m] u) x‖ ≤
      (N : ℝ) ^ m * ‖iteratedFDeriv ℝ (k + 2 * m) u x‖ := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have heq : (k + 2) + 2 * m = k + 2 * (m + 1) := by omega
    have hm : ContDiff ℝ (((k + 2) + 2 * m : ℕ) : ℕ∞) u := by rwa [heq]
    have hstep := norm_iteratedFDeriv_negLaplacian_le (k := k)
      (contDiff_negLaplacian_iterate_nat m (k + 2) hm) x
    have hih := ih (k + 2) hm
    rw [heq] at hih
    calc ‖iteratedFDeriv ℝ k (negLaplacian (negLaplacian^[m] u)) x‖
        ≤ (N : ℝ) * ‖iteratedFDeriv ℝ (k + 2) (negLaplacian^[m] u) x‖ := hstep
      _ ≤ (N : ℝ) * ((N : ℝ) ^ m * ‖iteratedFDeriv ℝ (k + 2 * (m + 1)) u x‖) :=
          mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg N)
      _ = (N : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (k + 2 * (m + 1)) u x‖ := by ring

lemma negLaplacian_sub {N : ℕ} {u v : Euc N → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : Euc N) :
    negLaplacian (fun y => u y - v y) x = negLaplacian u x - negLaplacian v x := by
  rw [negLaplacian_eq_sum_fderiv (hu.sub hv), negLaplacian_eq_sum_fderiv hu,
    negLaplacian_eq_sum_fderiv hv]
  have h1 : fderiv ℝ (fun y => u y - v y) = fun y => fderiv ℝ u y - fderiv ℝ v y := by
    ext y w
    have hsub := ((hu.differentiable (by simp) y).hasFDerivAt.sub
      (hv.differentiable (by simp) y).hasFDerivAt).fderiv
    exact congr_arg (fun L => L w) hsub
  have h2 : fderiv ℝ (fderiv ℝ (fun y => u y - v y)) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x := by
    rw [h1]
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x
    have hdv : DifferentiableAt ℝ (fderiv ℝ v) x :=
      ((hv.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x
    exact (hdu.hasFDerivAt.sub hdv.hasFDerivAt).fderiv
  rw [h2]
  simp only [sub_apply, Finset.sum_sub_distrib]
  ring

lemma negLaplacian_add {N : ℕ} {u v : Euc N → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : Euc N) :
    negLaplacian (fun y => u y + v y) x = negLaplacian u x + negLaplacian v x := by
  rw [negLaplacian_eq_sum_fderiv (hu.add hv), negLaplacian_eq_sum_fderiv hu,
    negLaplacian_eq_sum_fderiv hv]
  have h1 : fderiv ℝ (fun y => u y + v y) = fun y => fderiv ℝ u y + fderiv ℝ v y := by
    ext y w
    have hadd := ((hu.differentiable (by simp) y).hasFDerivAt.add
      (hv.differentiable (by simp) y).hasFDerivAt).fderiv
    exact congr_arg (fun L => L w) hadd
  have h2 : fderiv ℝ (fderiv ℝ (fun y => u y + v y)) x =
      fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ v) x := by
    rw [h1]
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x
    have hdv : DifferentiableAt ℝ (fderiv ℝ v) x :=
      ((hv.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x
    exact (hdu.hasFDerivAt.add hdv.hasFDerivAt).fderiv
  rw [h2]
  simp only [add_apply, Finset.sum_add_distrib]
  ring

lemma negLaplacian_const_mul {N : ℕ} (c : ℝ) {u : Euc N → ℝ}
    (hu : ContDiff ℝ 2 u) (x : Euc N) :
    negLaplacian (fun y => c * u y) x = c * negLaplacian u x := by
  rw [negLaplacian_eq_sum_fderiv (contDiff_const.mul hu), negLaplacian_eq_sum_fderiv hu]
  have h1 : fderiv ℝ (fun y => c * u y) = fun y => c • fderiv ℝ u y := by
    ext y w
    have hcm := ((hu.differentiable (by simp) y).hasFDerivAt.const_mul c).fderiv
    exact congr_arg (fun L => L w) hcm
  have h2 : fderiv ℝ (fderiv ℝ (fun y => c * u y)) x = c • fderiv ℝ (fderiv ℝ u) x := by
    rw [h1]
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x
    exact (hdu.hasFDerivAt.const_smul c).fderiv
  rw [h2]
  simp [Finset.mul_sum]

lemma negLaplacian_comp_affine {N : ℕ} {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u)
    (a : ℝ) (c x : Euc N) :
    negLaplacian (fun y => u (a • (y - c))) x =
      a ^ 2 * negLaplacian u (a • (x - c)) := by
  unfold negLaplacian
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  set v := EuclideanSpace.single i (1 : ℝ)
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have hline : ∀ t : ℝ,
      deriv (fun τ : ℝ => u (a • (x + τ • v - c))) t =
        a * fderiv ℝ u (a • (x - c) + (a * t) • v) v := by
    intro t
    have hEq : (fun τ : ℝ => u (a • (x + τ • v - c))) =
        fun τ => u (a • (x - c) + (a * τ) • v) := by
      ext τ; congr 1; module
    rw [hEq]
    have hcomp := (hasDerivAt_line hd (a • (x - c)) v (a * t)).comp t
      ((hasDerivAt_id t).const_mul a)
    have hd_eq : (fun τ => u (a • (x - c) + (a * τ) • v)) =
        (fun s => u (a • (x - c) + s • v)) ∘ (fun τ => a * τ) := rfl
    rw [hd_eq, hcomp.deriv]
    simp [mul_comm]
  simp_rw [hline]
  have h2 := ((hasDerivAt_line_deriv hu (a • (x - c)) v (a * 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_mul a)).const_mul a
  have h2_eq : (fun t : ℝ => a * fderiv ℝ u (a • (x - c) + (a * t) • v) v) =
      fun t => a * ((fun s => fderiv ℝ u (a • (x - c) + s • v) v) (a * t)) := rfl
  have h3 := (hasDerivAt_line_deriv hu (a • (x - c)) v 0).deriv
  have h4 : (fun t : ℝ => deriv (fun τ : ℝ => u (a • (x - c) + τ • v)) t) =
      fun t => fderiv ℝ u (a • (x - c) + t • v) v := by
    ext t; exact (hasDerivAt_line hd (a • (x - c)) v t).deriv
  rw [h4, h3]
  have h5 := h2.deriv
  simp only [mul_zero, zero_smul, add_zero] at h5 h3 ⊢
  change deriv (fun t => a * ((fun s => fderiv ℝ u (a • (x - c) + s • v) v) (a * t))) 0 = _
  rw [show (fun t => a * ((fun s => fderiv ℝ u (a • (x - c) + s • v) v) (a * t))) =
      (fun t => a * ((fun s => fderiv ℝ u (a • (x - c) + s • v) v) ∘ (fun τ => a * τ)) t) from rfl]
  rw [h5]
  ring

lemma negLaplacian_iterate_sub {N : ℕ} (m : ℕ) {u v : Euc N → ℝ}
    (hu : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u) (hv : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) v) :
    negLaplacian^[m] (fun y => u y - v y) =
      fun y => negLaplacian^[m] u y - negLaplacian^[m] v y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hu' : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u :=
      hu.of_le (by exact_mod_cast (by omega : 2 * m ≤ 2 * (m + 1)))
    have hv' : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) v :=
      hv.of_le (by exact_mod_cast (by omega : 2 * m ≤ 2 * (m + 1)))
    rw [ih hu' hv']
    have heq : 2 + 2 * m = 2 * (m + 1) := by omega
    have hum : ContDiff ℝ 2 (negLaplacian^[m] u) :=
      contDiff_negLaplacian_iterate_nat m 2 (by rwa [heq])
    have hvm : ContDiff ℝ 2 (negLaplacian^[m] v) :=
      contDiff_negLaplacian_iterate_nat m 2 (by rwa [heq])
    exact negLaplacian_sub hum hvm x

lemma negLaplacian_iterate_const_mul {N : ℕ} (m : ℕ) (c : ℝ) {u : Euc N → ℝ}
    (hu : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u) :
    negLaplacian^[m] (fun y => c * u y) = fun y => c * negLaplacian^[m] u y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hu' : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u :=
      hu.of_le (by exact_mod_cast (by omega : 2 * m ≤ 2 * (m + 1)))
    rw [ih hu']
    have heq : 2 + 2 * m = 2 * (m + 1) := by omega
    have hum : ContDiff ℝ 2 (negLaplacian^[m] u) :=
      contDiff_negLaplacian_iterate_nat m 2 (by rwa [heq])
    exact negLaplacian_const_mul c hum x

lemma negLaplacian_iterate_comp_affine {N : ℕ} (m : ℕ) {u : Euc N → ℝ}
    (hu : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u) (a : ℝ) (c : Euc N) :
    negLaplacian^[m] (fun y => u (a • (y - c))) =
      fun x => a ^ (2 * m) * negLaplacian^[m] u (a • (x - c)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hu' : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u :=
      hu.of_le (by exact_mod_cast (by omega : 2 * m ≤ 2 * (m + 1)))
    rw [ih hu']
    have heq : 2 + 2 * m = 2 * (m + 1) := by omega
    have hum : ContDiff ℝ 2 (negLaplacian^[m] u) :=
      contDiff_negLaplacian_iterate_nat m 2 (by rwa [heq])
    have haff : ContDiff ℝ 2 (fun y : Euc N => a • (y - c)) :=
      (contDiff_id.sub contDiff_const).const_smul a
    have hcomp : ContDiff ℝ 2 (fun y => negLaplacian^[m] u (a • (y - c))) := hum.comp haff
    rw [negLaplacian_const_mul (a ^ (2 * m)) hcomp x, negLaplacian_comp_affine hum a c x]
    ring

lemma abs_second_diff_le {N : ℕ} {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u)
    {x z : Euc N} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ u) (x + τ • z)‖ ≤ M) :
    |u (x + z) + u (x - z) - 2 * u x| ≤ 2 * M * ‖z‖ ^ 2 := by
  set h : ℝ → ℝ := fun τ => u (x + τ • z)
  set h' : ℝ → ℝ := fun τ => fderiv ℝ u (x + τ • z) z
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have hh : ∀ τ, HasDerivAt h (h' τ) τ := fun τ => hasDerivAt_line hd x z τ
  have hh' : ∀ τ, HasDerivAt h' (fderiv ℝ (fderiv ℝ u) (x + τ • z) z z) τ :=
    fun τ => hasDerivAt_line_deriv hu x z τ
  have hdiff_h' : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |h' τ - h' (-τ)| ≤ 2 * M * ‖z‖ ^ 2 := by
    intro τ hτ
    have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h') (f' := fun t => fderiv ℝ (fderiv ℝ u) (x + t • z) z z)
      (s := Set.Icc (-1 : ℝ) 1) (C := M * ‖z‖ ^ 2) (x := -τ) (y := τ)
      (fun t _ => (hh' t).hasDerivWithinAt)
      (fun t ht => by
        change ‖fderiv ℝ (fderiv ℝ u) (x + t • z) z z‖ ≤ M * ‖z‖ ^ 2
        calc ‖fderiv ℝ (fderiv ℝ u) (x + t • z) z z‖
            ≤ ‖fderiv ℝ (fderiv ℝ u) (x + t • z) z‖ * ‖z‖ :=
              (fderiv ℝ (fderiv ℝ u) (x + t • z) z).le_opNorm z
          _ ≤ (‖fderiv ℝ (fderiv ℝ u) (x + t • z)‖ * ‖z‖) * ‖z‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ u) (x + t • z)).le_opNorm z)
                (norm_nonneg z)
          _ ≤ (M * ‖z‖) * ‖z‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg z)) (norm_nonneg z)
          _ = M * ‖z‖ ^ 2 := by ring)
      (convex_Icc _ _) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ ⟨by linarith [hτ.1], hτ.2⟩
    have hdist : ‖τ - (-τ)‖ ≤ 2 := by
      rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by linarith [hτ.1])]
      linarith [hτ.2]
    calc |h' τ - h' (-τ)| = ‖h' τ - h' (-τ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ M * ‖z‖ ^ 2 * ‖τ - (-τ)‖ := hsub
      _ ≤ M * ‖z‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 2 * M * ‖z‖ ^ 2 := by ring
  set ψ : ℝ → ℝ := fun τ => h τ + h (-τ) - 2 * h 0
  have hψ : ∀ τ, HasDerivAt ψ (h' τ - h' (-τ)) τ := by
    intro τ
    have hneg : HasDerivAt (fun t => h (-t)) (-h' (-τ)) τ := by
      have hc := (hh (-τ)).comp τ (hasDerivAt_neg τ)
      simpa [Function.comp_def] using hc
    have hadd : HasDerivAt (fun t => h t + h (-t) - 2 * h 0) (h' τ + -h' (-τ)) τ :=
      ((hh τ).add hneg).sub_const (2 * h 0)
    rwa [← sub_eq_add_neg] at hadd
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ψ) (f' := fun τ => h' τ - h' (-τ)) (s := Set.Icc (0 : ℝ) 1)
    (C := 2 * M * ‖z‖ ^ 2) (x := 0) (y := 1)
    (fun τ _ => (hψ τ).hasDerivWithinAt)
    (fun τ hτ => by simpa [Real.norm_eq_abs] using hdiff_h' τ hτ)
    (convex_Icc _ _) ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩
  have hψ0 : ψ 0 = 0 := by simp [ψ]; ring
  have hψ1 : ψ 1 = u (x + z) + u (x - z) - 2 * u x := by
    simp [ψ, h, sub_eq_add_neg]
  rw [hψ1, hψ0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hbound
  exact hbound

def secondDiffDom (N : ℕ) (r M0 M2 : ℝ) (z : Euc N) : ℝ :=
  (Metric.ball (0 : Euc N) 1).indicator (fun w => 2 * M2 * ‖w‖ ^ (-((N : ℝ) + r - 2))) z +
    (Metric.ball (0 : Euc N) 1)ᶜ.indicator (fun w => 4 * M0 * ‖w‖ ^ (-((N : ℝ) + r))) z

lemma integrable_secondDiffDom {N : ℕ} (hN : 1 ≤ N) {r M0 M2 : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    Integrable (secondDiffDom N r M0 M2) := by
  unfold secondDiffDom
  refine Integrable.add ?_ ?_
  · rw [integrable_indicator_iff measurableSet_ball]
    exact (integrableOn_ball_norm_rpow hN (by linarith : (N : ℝ) + r - 2 < (N : ℝ))).const_mul _
  · rw [integrable_indicator_iff measurableSet_ball.compl]
    exact (integrableOn_compl_ball_norm_rpow (by linarith : (N : ℝ) < (N : ℝ) + r)
      zero_lt_one).const_mul _

lemma norm_second_diff_div_le_dom {N : ℕ} {r M0 M2 : ℝ}
    {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u)
    (hM0 : ∀ y, |u y| ≤ M0) (hM2 : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M2)
    (x z : Euc N) :
    ‖(u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ ((N : ℝ) + r)‖ ≤
      secondDiffDom N r M0 M2 z := by
  have hM0_nn : 0 ≤ M0 := le_trans (abs_nonneg _) (hM0 0)
  have hM2_nn : 0 ≤ M2 := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ u) 0)) (hM2 0)
  unfold secondDiffDom
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  by_cases hz0 : z = 0
  · subst hz0
    simp only [add_zero, sub_zero, norm_zero]
    have hnum : u x + u x - 2 * u x = 0 := by ring
    rw [hnum, abs_zero, zero_div]
    have h1 : 0 ≤ (Metric.ball (0 : Euc N) 1).indicator
        (fun w => 2 * M2 * ‖w‖ ^ (-((N : ℝ) + r - 2))) 0 :=
      Set.indicator_nonneg (fun w _ => by positivity) _
    have h2 : 0 ≤ (Metric.ball (0 : Euc N) 1)ᶜ.indicator
        (fun w => 4 * M0 * ‖w‖ ^ (-((N : ℝ) + r))) 0 :=
      Set.indicator_nonneg (fun w _ => by positivity) _
    linarith
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    by_cases hball : z ∈ Metric.ball (0 : Euc N) 1
    · rw [Set.indicator_of_mem hball, Set.indicator_of_notMem (by simpa using hball), add_zero]
      have hsd := abs_second_diff_le hu hM2_nn (x := x) (z := z) (fun τ _ => hM2 _)
      calc |u (x + z) + u (x - z) - 2 * u x| / ‖z‖ ^ ((N : ℝ) + r)
          ≤ (2 * M2 * ‖z‖ ^ 2) / ‖z‖ ^ ((N : ℝ) + r) :=
            div_le_div_of_nonneg_right hsd (Real.rpow_nonneg (norm_nonneg z) _)
        _ = 2 * M2 * ‖z‖ ^ (-((N : ℝ) + r - 2)) := by
            rw [mul_div_assoc, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_sub hzpos]
            congr 2; push_cast; ring
    · have hcompl : z ∈ (Metric.ball (0 : Euc N) 1)ᶜ := hball
      rw [Set.indicator_of_notMem hball, Set.indicator_of_mem hcompl, zero_add]
      have hsd : |u (x + z) + u (x - z) - 2 * u x| ≤ 4 * M0 := by
        calc |u (x + z) + u (x - z) - 2 * u x|
            ≤ |u (x + z) + u (x - z)| + |2 * u x| := abs_sub _ _
          _ ≤ (|u (x + z)| + |u (x - z)|) + 2 * |u x| := by
              have := abs_add_le (u (x + z)) (u (x - z))
              rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
          _ ≤ M0 + M0 + 2 * M0 := by linarith [hM0 (x + z), hM0 (x - z), hM0 x]
          _ = 4 * M0 := by ring
      calc |u (x + z) + u (x - z) - 2 * u x| / ‖z‖ ^ ((N : ℝ) + r)
          ≤ (4 * M0) / ‖z‖ ^ ((N : ℝ) + r) :=
            div_le_div_of_nonneg_right hsd (Real.rpow_nonneg (norm_nonneg z) _)
        _ = 4 * M0 * ‖z‖ ^ (-((N : ℝ) + r)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg z)]

lemma integrable_second_diff_div_norm {N : ℕ} (hN : 1 ≤ N) {r M0 M2 : ℝ}
    (hr0 : 0 < r) (hr2 : r < 2) {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u)
    (hM0 : ∀ y, |u y| ≤ M0) (hM2 : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M2) (x : Euc N) :
    Integrable (fun z : Euc N => (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ ((N : ℝ) + r)) := by
  refine (integrable_secondDiffDom hN hr0 hr2 (M0 := M0) (M2 := M2)).mono' ?_ ?_
  · have huc : Continuous u := hu.continuous
    refine Measurable.aestronglyMeasurable ?_
    exact (((huc.comp (continuous_const.add continuous_id)).measurable.add
      (huc.comp (continuous_const.sub continuous_id)).measurable).sub measurable_const).div
      (continuous_norm.measurable.pow_const _)
  · exact Eventually.of_forall fun z => norm_second_diff_div_le_dom hu hM0 hM2 x z

lemma abs_fracLapHalfStep_le {N : ℕ} (hN : 1 ≤ N) {r M0 M2 : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r < 2) {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u)
    (hM0 : ∀ y, |u y| ≤ M0) (hM2 : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M2) (x : Euc N) :
    |fracLapHalfStep r u x| ≤
      if r = 0 then M0
      else (fracConst N (r / 2) / 2) * ∫ z : Euc N, secondDiffDom N r M0 M2 z := by
  unfold fracLapHalfStep
  split_ifs with hr
  · exact hM0 x
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hcpos : 0 < fracConst N (r / 2) / 2 :=
      div_pos (fracConst_pos (by linarith) (by linarith)) zero_lt_two
    rw [abs_mul, abs_neg, abs_of_pos hcpos]
    refine mul_le_mul_of_nonneg_left ?_ hcpos.le
    calc |∫ z : Euc N, (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ ((N : ℝ) + r)|
        = ‖∫ z : Euc N, (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ ((N : ℝ) + r)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ z : Euc N, ‖(u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ ((N : ℝ) + r)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : Euc N, secondDiffDom N r M0 M2 z :=
          integral_mono (integrable_second_diff_div_norm hN hrpos hr2 hu hM0 hM2 x).norm
            (integrable_secondDiffDom hN hrpos hr2)
            (fun z => norm_second_diff_div_le_dom hu hM0 hM2 x z)

lemma continuous_fracLapHalfStep {N : ℕ} (hN : 1 ≤ N) {r M0 M2 : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r < 2) {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u)
    (hM0 : ∀ y, |u y| ≤ M0) (hM2 : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M2) :
    Continuous (fracLapHalfStep r u) := by
  unfold fracLapHalfStep
  split_ifs with hr
  · exact hu.continuous
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    refine continuous_const.mul ?_
    refine continuous_of_dominated
      (bound := secondDiffDom N r M0 M2)
      (fun x => (integrable_second_diff_div_norm hN hrpos hr2 hu hM0 hM2 x).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun z => norm_second_diff_div_le_dom hu hM0 hM2 x z)
      (integrable_secondDiffDom hN hrpos hr2)
      (Eventually.of_forall fun z => ?_)
    have huc := hu.continuous
    exact (((huc.comp (continuous_id.add continuous_const)).add
      (huc.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul huc)).div_const _

lemma fracLapHalfStep_sub {N : ℕ} (hN : 1 ≤ N) {r M0 M2 : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r < 2) {u v : Euc N → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu0 : ∀ y, |u y| ≤ M0) (hu2 : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M2)
    (hv0 : ∀ y, |v y| ≤ M0) (hv2 : ∀ y, ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ M2) (x : Euc N) :
    fracLapHalfStep r (fun y => u y - v y) x = fracLapHalfStep r u x - fracLapHalfStep r v x := by
  unfold fracLapHalfStep
  split_ifs with hr
  · rfl
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hiu := integrable_second_diff_div_norm hN hrpos hr2 hu hu0 hu2 x
    have hiv := integrable_second_diff_div_norm hN hrpos hr2 hv hv0 hv2 x
    have hfun : (fun z : Euc N =>
        ((u (x + z) - v (x + z)) + (u (x - z) - v (x - z)) - 2 * (u x - v x)) /
          ‖z‖ ^ ((N : ℝ) + r)) =
        fun z => (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ ((N : ℝ) + r) -
          (v (x + z) + v (x - z) - 2 * v x) / ‖z‖ ^ ((N : ℝ) + r) := by
      ext z; ring
    rw [hfun, integral_sub hiu hiv]
    ring

lemma fracLapHalfStep_const_mul {N : ℕ} {r : ℝ} (c : ℝ) (u : Euc N → ℝ) (x : Euc N) :
    fracLapHalfStep r (fun y => c * u y) x = c * fracLapHalfStep r u x := by
  unfold fracLapHalfStep
  split_ifs with hr
  · rfl
  · have hfun : (fun z : Euc N =>
        (c * u (x + z) + c * u (x - z) - 2 * (c * u x)) / ‖z‖ ^ ((N : ℝ) + r)) =
        fun z => c * ((u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ ((N : ℝ) + r)) := by
      ext z; ring
    rw [hfun, integral_const_mul]
    ring

lemma fracLapHalfStep_comp_affine {N : ℕ} {r a : ℝ} (ha : 0 < a)
    (u : Euc N → ℝ) (c x : Euc N) :
    fracLapHalfStep r (fun y => u (a • (y - c))) x =
      a ^ r * fracLapHalfStep r u (a • (x - c)) := by
  unfold fracLapHalfStep
  split_ifs with hr
  · simp [hr]
  · set f : Euc N → ℝ := fun z =>
      (u (a • (x + z - c)) + u (a • (x - z - c)) - 2 * u (a • (x - c))) /
        ‖z‖ ^ ((N : ℝ) + r)
    have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euc N)) f a⁻¹
      (hR := inv_nonneg.2 ha.le)
    have hfin : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
    rw [hfin, smul_eq_mul, inv_pow, inv_inv] at hcomp
    have hf_eq : (fun w : Euc N => f (a⁻¹ • w)) =
        fun w => a ^ ((N : ℝ) + r) *
          ((u (a • (x - c) + w) + u (a • (x - c) - w) - 2 * u (a • (x - c))) /
            ‖w‖ ^ ((N : ℝ) + r)) := by
      ext w
      have h1 : a • (x + a⁻¹ • w - c) = a • (x - c) + w := by
        rw [sub_eq_add_neg, add_assoc, add_comm (a⁻¹ • w), ← add_assoc, ← sub_eq_add_neg,
          smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      have h2 : a • (x - a⁻¹ • w - c) = a • (x - c) - w := by
        rw [sub_right_comm, smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      simp only [f, h1, h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le),
        Real.mul_rpow (inv_nonneg.2 ha.le) (norm_nonneg w), Real.inv_rpow ha.le]
      rw [div_mul_eq_div_div, div_inv_eq_mul]
      ring
    rw [hf_eq, integral_const_mul] at hcomp
    have hint : ∫ z : Euc N, f z =
        a ^ r * ∫ w : Euc N,
          (u (a • (x - c) + w) + u (a • (x - c) - w) - 2 * u (a • (x - c))) /
            ‖w‖ ^ ((N : ℝ) + r) := by
      have haN : (a ^ N : ℝ) ≠ 0 := pow_ne_zero N ha.ne'
      have hmul : (a ^ N : ℝ)⁻¹ * (a ^ N * ∫ z, f z) =
          (a ^ N : ℝ)⁻¹ * (a ^ ((N : ℝ) + r) * ∫ w,
            (u (a • (x - c) + w) + u (a • (x - c) - w) - 2 * u (a • (x - c))) /
              ‖w‖ ^ ((N : ℝ) + r)) := by
        rw [← hcomp]
      rw [← mul_assoc, inv_mul_cancel₀ haN, one_mul] at hmul
      rw [hmul, ← mul_assoc, ← Real.rpow_natCast a N, Real.rpow_add ha, ← mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne', one_mul]
    change -(fracConst N (r / 2) / 2) * ∫ z : Euc N, f z = _
    rw [hint]
    ring

lemma floor_half_rem {s : ℝ} (hs : 0 < s) :
    0 ≤ s - 2 * (⌊s / 2⌋₊ : ℝ) ∧ s - 2 * (⌊s / 2⌋₊ : ℝ) < 2 := by
  have h1 : (⌊s / 2⌋₊ : ℝ) ≤ s / 2 := Nat.floor_le (by linarith)
  have h2 : s / 2 < (⌊s / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (s / 2)
  exact ⟨by linarith, by linarith⟩

lemma fracLapHalf_const_mul {N : ℕ} {s : ℝ} (c : ℝ) {u : Euc N → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Euc N) :
    fracLapHalf s (fun y => c * u y) x = c * fracLapHalf s u x := by
  unfold fracLapHalf
  rw [negLaplacian_iterate_const_mul ⌊s / 2⌋₊ c (contDiff_of_top_nat hu _),
    fracLapHalfStep_const_mul]

lemma fracLapHalf_comp_affine {N : ℕ} {s a : ℝ} (ha : 0 < a)
    {u : Euc N → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (c x : Euc N) :
    fracLapHalf s (fun y => u (a • (y - c))) x =
      a ^ s * fracLapHalf s u (a • (x - c)) := by
  unfold fracLapHalf
  set m := ⌊s / 2⌋₊
  set r := s - 2 * (m : ℝ)
  rw [negLaplacian_iterate_comp_affine m (contDiff_of_top_nat hu _) a c, fracLapHalfStep_const_mul,
    fracLapHalfStep_comp_affine ha, ← mul_assoc, ← Real.rpow_natCast a (2 * m),
    ← Real.rpow_add ha]
  congr 2
  push_cast
  simp [r]

lemma struweU_eq_scaled_bubbleU {N : ℕ} {s t : ℝ} (ht : t < 1)
    (σ x : Euc N) :
    struweU s σ t x =
      (1 - t) ^ (-(((N : ℝ) - 2 * s) / 2)) * bubbleU s ((1 - t)⁻¹ • (x - t • σ)) := by
  unfold struweU bubbleU
  set ε := 1 - t
  have hε : 0 < ε := by linarith
  have hnorm : ‖ε⁻¹ • (x - t • σ)‖ ^ 2 = ε⁻¹ ^ 2 * ‖x - t • σ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), mul_pow]
  rw [hnorm]
  have hbase : ε / (ε ^ 2 + ‖x - t • σ‖ ^ 2) =
      ε⁻¹ * (1 + ε⁻¹ ^ 2 * ‖x - t • σ‖ ^ 2)⁻¹ := by
    field_simp [hε.ne']
  rw [hbase, Real.mul_rpow (inv_nonneg.2 hε.le) (by positivity),
    Real.inv_rpow hε.le, Real.inv_rpow (by positivity),
    Real.rpow_neg hε.le, Real.rpow_neg (by positivity)]

lemma contDiff_rpow_add_norm_sq {N : ℕ} {a : ℝ} (ha : 0 < a) (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc N => (a + ‖y‖ ^ 2) ^ β) := by
  have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc N => ‖y‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc N => a + ‖y‖ ^ 2) :=
    contDiff_const.add hnorm
  exact hbase.rpow_const_of_ne (fun y => ne_of_gt (by positivity))

lemma contDiff_bubbleU {N : ℕ} (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bubbleU (N := N) s) :=
  contDiff_rpow_add_norm_sq zero_lt_one _

lemma contDiff_struweU {N : ℕ} {s t : ℝ} (ht : t < 1) (σ : Euc N) :
    ContDiff ℝ (⊤ : ℕ∞) (struweU s σ t) := by
  have hfun : struweU s σ t =
      fun y => (1 - t) ^ (-(((N : ℝ) - 2 * s) / 2)) *
        bubbleU s ((1 - t)⁻¹ • (y - t • σ)) := funext (struweU_eq_scaled_bubbleU ht σ)
  rw [hfun]
  exact contDiff_const.mul ((contDiff_bubbleU s).comp
    ((contDiff_id.sub contDiff_const).const_smul (1 - t)⁻¹))

lemma fracLapHalf_struweU {N : ℕ} {s t : ℝ} (ht : t < 1) (σ x : Euc N) :
    fracLapHalf s (struweU s σ t) x =
      (1 - t) ^ (-(N : ℝ) / 2) *
        fracLapHalf s (bubbleU s) ((1 - t)⁻¹ • (x - t • σ)) := by
  have hε : 0 < 1 - t := by linarith
  have hfun : struweU s σ t =
      fun y => (1 - t) ^ (-(((N : ℝ) - 2 * s) / 2)) *
        bubbleU s ((1 - t)⁻¹ • (y - t • σ)) := funext (struweU_eq_scaled_bubbleU ht σ)
  rw [hfun]
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc N => bubbleU s ((1 - t)⁻¹ • (y - t • σ))) :=
    (contDiff_bubbleU s).comp ((contDiff_id.sub contDiff_const).const_smul (1 - t)⁻¹)
  rw [fracLapHalf_const_mul _ hcomp x,
    fracLapHalf_comp_affine (inv_pos.2 hε) (contDiff_bubbleU s) (t • σ) x,
    ← mul_assoc, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, ← Real.rpow_add hε]
  congr 2
  ring

/-! ### Section 3: Compact scaling derivative bounds, cutoff error, and bubble decay -/

lemma exists_bound_iteratedFDeriv_rpow_sq {N : ℕ} (α : ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (y : Euc N), 0 < a → a ≤ ‖y‖ ^ 2 →
      ‖iteratedFDeriv ℝ k (fun z : Euc N => (a + ‖z‖ ^ 2) ^ (-α)) y‖ ≤
        M * ‖y‖ ^ (-2 * α - (k : ℝ)) := by
  set U0 : Set (ℝ × Euc N) := {p | 0 < p.1 + ‖p.2‖ ^ 2}
  have hU0_open : IsOpen U0 :=
    isOpen_lt continuous_const (continuous_fst.add (continuous_norm.comp continuous_snd |>.pow 2))
  set F : ℝ × Euc N → ℝ := fun p => (p.1 + ‖p.2‖ ^ 2) ^ (-α)
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F U0 := by
    have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc N => p.1 + ‖p.2‖ ^ 2) :=
      contDiff_fst.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
    exact hbase.contDiffOn.rpow_const_of_ne (fun p hp => ne_of_gt hp)
  have hcont_norm : ContinuousOn (fun p : ℝ × Euc N => ‖iteratedFDeriv ℝ k F p‖) U0 := by
    have hc : ContinuousOn (iteratedFDerivWithin ℝ k F U0) U0 :=
      hF_smooth.continuousOn_iteratedFDerivWithin (nat_le_top_enat k) hU0_open.uniqueDiffOn
    refine hc.norm.congr fun p hp => ?_
    dsimp only
    rw [iteratedFDerivWithin_of_isOpen k hU0_open hp]
  set K : Set (ℝ × Euc N) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc N) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  have hK_sub : K ⊆ U0 := by
    intro p ⟨hp1, hp2⟩
    change 0 < p.1 + ‖p.2‖ ^ 2
    have hnorm : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere] using hp2
    rw [hnorm]; linarith [hp1.1]
  have hbdd : BddAbove ((fun p => ‖iteratedFDeriv ℝ k F p‖) '' K) :=
    (hK_compact.image_of_continuousOn (hcont_norm.mono hK_sub)).bddAbove
  obtain ⟨M0, hM0⟩ := hbdd
  refine ⟨max M0 0, le_max_right _ _, fun a y ha hay => ?_⟩
  set R : ℝ := ‖y‖
  have hR_pos : 0 < R := by
    by_contra hR0
    have : R = 0 := le_antisymm (not_lt.1 hR0) (norm_nonneg y)
    rw [this] at hay; norm_num at hay; linarith
  set b : ℝ := a / R ^ 2
  have hb_pos : 0 < b := div_pos ha (pow_pos hR_pos 2)
  have hb_le : b ≤ 1 := (div_le_one (pow_pos hR_pos 2)).2 hay
  set u : Euc N := R⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le)]
    exact inv_mul_cancel₀ hR_pos.ne'
  have hbu_K : (b, u) ∈ K := ⟨⟨hb_pos.le, hb_le⟩, by simpa [Metric.mem_sphere] using hu_norm⟩
  have hFb_le : ‖iteratedFDeriv ℝ k F (b, u)‖ ≤ max M0 0 :=
    le_trans (hM0 ⟨(b, u), hbu_K, rfl⟩) (le_max_left _ _)
  set fb : Euc N → ℝ := fun z => (b + ‖z‖ ^ 2) ^ (-α)
  set fa : Euc N → ℝ := fun z => (a + ‖z‖ ^ 2) ^ (-α)
  have hfb_bound : ‖iteratedFDeriv ℝ k fb u‖ ≤ max M0 0 := by
    set g : Euc N →L[ℝ] ℝ × Euc N := ContinuousLinearMap.inr ℝ ℝ (Euc N)
    set G : ℝ × Euc N → ℝ := fun w => F ((b, 0) + w)
    set s : Set (ℝ × Euc N) := (fun w => (b, 0) + w) ⁻¹' U0
    have hs_open : IsOpen s := hU0_open.preimage (continuous_const.add continuous_id)
    have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G s :=
      hF_smooth.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hw => hw)
    have hgs : g ⁻¹' s = Set.univ := by
      ext z; simp [s, U0, g, add_zero]
      exact lt_of_lt_of_le hb_pos (le_add_of_nonneg_right (sq_nonneg _))
    have hgu_s : g u ∈ s := by
      rw [← Set.mem_preimage, hgs]; exact Set.mem_univ u
    have hGcomp : G ∘ g = fb := by ext z; simp [G, g, F, fb]
    have hcr := g.iteratedFDerivWithin_comp_right hG_smooth hs_open.uniqueDiffOn
      (by rw [hgs]; exact uniqueDiffOn_univ) hgu_s (i := k) (nat_le_top_enat k)
    rw [hgs, hGcomp, iteratedFDerivWithin_univ,
      iteratedFDerivWithin_of_isOpen k hs_open hgu_s] at hcr
    have hG_eq : iteratedFDeriv ℝ k G (g u) = iteratedFDeriv ℝ k F (b, u) := by
      have := iteratedFDeriv_comp_add_left (𝕜 := ℝ) k (b, (0 : Euc N)) (g u) (f := F)
      simpa [G, g] using this
    rw [hcr, hG_eq]
    have hnorm_cr := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ k F (b, u)) (fun _ : Fin k => g)
    have hg_norm : ‖g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simp [g, Prod.norm_def]
    have hprod_le : (∏ _i : Fin k, ‖g‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hg_norm)
    calc ‖(iteratedFDeriv ℝ k F (b, u)).compContinuousLinearMap fun _ => g‖
        ≤ ‖iteratedFDeriv ℝ k F (b, u)‖ * ∏ _i : Fin k, ‖g‖ := hnorm_cr
      _ ≤ ‖iteratedFDeriv ℝ k F (b, u)‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ k F (b, u)‖ := mul_one _
      _ ≤ max M0 0 := hFb_le
  have hfa_smooth : ContDiff ℝ (k : ℕ) fa :=
    contDiff_of_top_nat (contDiff_rpow_add_norm_sq ha (-α)) k
  have hfb_smooth : ContDiff ℝ (k : ℕ) fb :=
    contDiff_of_top_nat (contDiff_rpow_add_norm_sq hb_pos (-α)) k
  have hscale_fun : (fun w : Euc N => fa (R • w)) = fun w => R ^ (-2 * α) • fb w := by
    ext w
    simp only [fa, fb, smul_eq_mul, norm_smul, Real.norm_of_nonneg hR_pos.le, mul_pow]
    have hbase : a + R ^ 2 * ‖w‖ ^ 2 = R ^ 2 * (b + ‖w‖ ^ 2) := by
      simp only [b]; field_simp [hR_pos.ne']
    rw [hbase, Real.mul_rpow (sq_nonneg R) (by positivity),
      ← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]
    congr 2; push_cast; ring
  have hL := congr_fun (iteratedFDeriv_comp_const_smul R hfa_smooth) u
  rw [hscale_fun, iteratedFDeriv_const_smul_apply' hfb_smooth.contDiffAt] at hL
  have hRu : R • u = y := by simp [u, smul_smul, mul_inv_cancel₀ hR_pos.ne']
  rw [hRu] at hL
  have hnorm_eq : R ^ k * ‖iteratedFDeriv ℝ k fa y‖ =
      R ^ (-2 * α) * ‖iteratedFDeriv ℝ k fb u‖ := by
    have := congr_arg norm hL
    simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg hR_pos.le k),
      Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le (-2 * α))] at this
    exact this.symm
  have hRk_pos : 0 < R ^ k := pow_pos hR_pos k
  calc ‖iteratedFDeriv ℝ k fa y‖
      = (R ^ k)⁻¹ * (R ^ k * ‖iteratedFDeriv ℝ k fa y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hRk_pos.ne', one_mul]
    _ = (R ^ k)⁻¹ * (R ^ (-2 * α) * ‖iteratedFDeriv ℝ k fb u‖) := by rw [hnorm_eq]
    _ ≤ (R ^ k)⁻¹ * (R ^ (-2 * α) * max M0 0) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfb_bound (Real.rpow_nonneg hR_pos.le _))
          (inv_nonneg.2 hRk_pos.le)
    _ = max M0 0 * R ^ (-2 * α - (k : ℝ)) := by
        rw [← Real.rpow_natCast R k, ← Real.rpow_neg hR_pos.le, ← mul_assoc, ← Real.rpow_add hR_pos]
        ring_nf

lemma exists_bound_iteratedFDeriv_one_add_norm_sq {N : ℕ} {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Euc N,
      ‖iteratedFDeriv ℝ k (fun z : Euc N => (1 + ‖z‖ ^ 2) ^ (-β)) y‖ ≤
        C * (1 + ‖y‖) ^ (-(2 * β + (k : ℝ))) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedFDeriv_rpow_sq (N := N) β k
  set f : Euc N → ℝ := fun z => (1 + ‖z‖ ^ 2) ^ (-β)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_rpow_add_norm_sq zero_lt_one (-β)
  have hcont : Continuous (fun y => ‖iteratedFDeriv ℝ k f y‖) :=
    (hf_smooth.continuous_iteratedFDeriv (nat_le_top_enat k)).norm
  obtain ⟨M1, hM1⟩ := ((isCompact_closedBall (0 : Euc N) 1).image hcont).bddAbove
  set C := max (max M1 0 * (2 : ℝ) ^ (2 * β + (k : ℝ))) (M * (2 : ℝ) ^ (2 * β + (k : ℝ)))
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ 1
  · have hy_mem : y ∈ Metric.closedBall (0 : Euc N) 1 := by simpa [Metric.mem_closedBall] using hy
    have hb1 : ‖iteratedFDeriv ℝ k f y‖ ≤ max M1 0 :=
      le_trans (hM1 ⟨y, hy_mem, rfl⟩) (le_max_left _ _)
    have h2 : (2 : ℝ) ^ (-(2 * β + (k : ℝ))) ≤ (1 + ‖y‖) ^ (-(2 * β + (k : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hcancel : (2 : ℝ) ^ (2 * β + (k : ℝ)) * (2 : ℝ) ^ (-(2 * β + (k : ℝ))) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    calc ‖iteratedFDeriv ℝ k f y‖
        ≤ max M1 0 := hb1
      _ = max M1 0 * (2 : ℝ) ^ (2 * β + (k : ℝ)) * (2 : ℝ) ^ (-(2 * β + (k : ℝ))) := by
          rw [mul_assoc, hcancel, mul_one]
      _ ≤ max M1 0 * (2 : ℝ) ^ (2 * β + (k : ℝ)) * (1 + ‖y‖) ^ (-(2 * β + (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ C * (1 + ‖y‖) ^ (-(2 * β + (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  · have hy1 : 1 ≤ ‖y‖ := le_of_not_ge hy
    have hsq : (1 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith
    have hb := hM 1 y zero_lt_one hsq
    have h1y : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
    have hp : ‖y‖ ^ (-(2 * β + (k : ℝ))) ≤
        (2 : ℝ) ^ (2 * β + (k : ℝ)) * (1 + ‖y‖) ^ (-(2 * β + (k : ℝ))) := by
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h1y (by linarith : -(2 * β + k) ≤ 0)
      rw [Real.mul_rpow zero_le_two (norm_nonneg y)] at hpow
      have hcancel : (2 : ℝ) ^ (2 * β + (k : ℝ)) * (2 : ℝ) ^ (-(2 * β + (k : ℝ))) = 1 := by
        rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
      calc ‖y‖ ^ (-(2 * β + (k : ℝ)))
          = (2 : ℝ) ^ (2 * β + (k : ℝ)) *
              ((2 : ℝ) ^ (-(2 * β + (k : ℝ))) * ‖y‖ ^ (-(2 * β + (k : ℝ)))) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ (2 : ℝ) ^ (2 * β + (k : ℝ)) * (1 + ‖y‖) ^ (-(2 * β + (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hexp : -2 * β - (k : ℝ) = -(2 * β + (k : ℝ)) := by ring
    rw [hexp] at hb
    calc ‖iteratedFDeriv ℝ k f y‖
        ≤ M * ‖y‖ ^ (-(2 * β + (k : ℝ))) := hb
      _ ≤ M * ((2 : ℝ) ^ (2 * β + (k : ℝ)) * (1 + ‖y‖) ^ (-(2 * β + (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left hp hM0
      _ = (M * (2 : ℝ) ^ (2 * β + (k : ℝ))) * (1 + ‖y‖) ^ (-(2 * β + (k : ℝ))) := by ring
      _ ≤ C * (1 + ‖y‖) ^ (-(2 * β + (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact Filter.EventuallyEq.iteratedFDerivWithin_eq (by simpa [nhdsWithin_univ] using h)
    h.eq_of_nhds k

lemma exists_bound_iteratedFDeriv_one_sub_cutoff {N : ℕ} {φ : Euc N → ℝ}
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hφ_bdd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Euc N, ‖iteratedFDeriv ℝ k (fun y => 1 - φ y) x‖ ≤ B := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hφ_bdd x).2])]
    linarith [(hφ_bdd x).1]
  · have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ k (fun y => 1 - φ y) x‖) :=
      ((contDiff_const.sub hφ_smooth).continuous_iteratedFDeriv (nat_le_top_enat k)).norm
    obtain ⟨B0, hB0⟩ := (hφ_cs.isCompact.image hcont).bddAbove
    refine ⟨max B0 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport φ
    · exact le_trans (hB0 ⟨x, hx, rfl⟩) (le_max_left _ _)
    · have hev : (fun y => 1 - φ y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
        filter_upwards [h0] with y hy
        simp [hy]
      rw [iteratedFDeriv_eq_of_eventuallyEq hev k]
      have h0 : iteratedFDeriv ℝ k (fun _ : Euc N => (1 : ℝ)) x = 0 := by
        simp [iteratedFDeriv_const_of_ne hk]
      rw [h0, norm_zero]
      exact le_max_right _ _

lemma exists_uniform_cutoff_error_bound {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs0 : 0 < s) (hsN : s < (N : ℝ) / 2)
    {σ : Euc N} (hσ : ‖σ‖ = 1) {φ : Euc N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hφ_bdd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφ_one : ∀ x ∈ Metric.ball σ δ, φ x = 1) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      (∀ t ∈ Set.Ioo (1 - δ / 2) 1, ∃ M0 M2 : ℝ,
        (∀ y : Euc N, |negLaplacian^[⌊s / 2⌋₊] (fun z => (1 - φ z) * struweU s σ t z) y| ≤ M0) ∧
        (∀ y : Euc N, ‖fderiv ℝ (fderiv ℝ
          (negLaplacian^[⌊s / 2⌋₊] (fun z => (1 - φ z) * struweU s σ t z))) y‖ ≤ M2)) ∧
      (∀ t ∈ Set.Ioo (1 - δ / 2) 1, ∀ x : Euc N,
        |fracLapHalf s (fun y => (1 - φ y) * struweU s σ t y) x| ≤
          C0 * (1 - t) ^ (((N : ℝ) - 2 * s) / 2)) := by
  set α : ℝ := ((N : ℝ) - 2 * s) / 2
  have hα : 0 < α := by simp only [α]; linarith
  set m : ℕ := ⌊s / 2⌋₊
  set r : ℝ := s - 2 * (m : ℝ)
  have ⟨hr0, hr2⟩ := floor_half_rem hs0
  have hB : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Euc N,
      ‖iteratedFDeriv ℝ j (fun y => 1 - φ y) x‖ ≤ B :=
    fun j => exists_bound_iteratedFDeriv_one_sub_cutoff hφ_smooth hφ_cs hφ_bdd j
  choose B hB0 hB_le using hB
  have hM : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (y : Euc N), 0 < a → a ≤ ‖y‖ ^ 2 →
      ‖iteratedFDeriv ℝ j (fun z : Euc N => (a + ‖z‖ ^ 2) ^ (-α)) y‖ ≤
        M * ‖y‖ ^ (-2 * α - (j : ℝ)) :=
    fun j => exists_bound_iteratedFDeriv_rpow_sq α j
  choose M hM0 hM_le using hM
  set K : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1),
    ((k.choose i : ℝ) * B i) * (M (k - i) * (δ / 2) ^ (-2 * α - ((k - i : ℕ) : ℝ)))
  have hK_nn : ∀ k, 0 ≤ K k := fun k => Finset.sum_nonneg fun i _ => by
    have : 0 ≤ B i := hB0 i
    have : 0 ≤ M (k - i) := hM0 (k - i)
    positivity
  have hw_deriv : ∀ t ∈ Set.Ioo (1 - δ / 2) 1, ∀ (k : ℕ) (x : Euc N),
      ‖iteratedFDeriv ℝ k
        (fun y => (1 - φ y) * ((1 - t) ^ 2 + ‖y - t • σ‖ ^ 2) ^ (-α)) x‖ ≤ K k := by
    intro t ht k x
    set ε := 1 - t
    have hε0 : 0 < ε := by linarith [ht.2]
    have hεδ : ε < δ / 2 := by linarith [ht.1]
    set hε : Euc N → ℝ := fun y => (ε ^ 2 + ‖y - t • σ‖ ^ 2) ^ (-α)
    by_cases hnear : x ∈ Metric.ball (t • σ) (δ / 2)
    · have hev : (fun y => (1 - φ y) * hε y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : Metric.ball (t • σ) (δ / 2) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hnear
        filter_upwards [hopen] with y hy
        have hyσ : y ∈ Metric.ball σ δ := by
          rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
          have htri : ‖y - σ‖ ≤ ‖y - t • σ‖ + ‖t • σ - σ‖ := by
            simpa using norm_add_le (y - t • σ) (t • σ - σ)
          have htσ : ‖t • σ - σ‖ = ε := by
            have : t • σ - σ = (-ε) • σ := by simp only [ε]; module
            rw [this, norm_smul, hσ, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hε0]
          linarith
        simp [hφ_one y hyσ]
      rw [iteratedFDeriv_eq_of_eventuallyEq hev k]
      have h0 : iteratedFDeriv ℝ k (fun _ : Euc N => (0 : ℝ)) x = 0 := by
        by_cases hk0 : k = 0
        · subst hk0; ext; simp
        · simp [iteratedFDeriv_const_of_ne hk0]
      rw [h0, norm_zero]
      exact hK_nn k
    · have hfar : δ / 2 ≤ ‖x - t • σ‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hnear
      have hhε_smooth : ContDiff ℝ (⊤ : ℕ∞) hε :=
        (contDiff_rpow_add_norm_sq (pow_pos hε0 2) (-α)).comp (contDiff_id.sub contDiff_const)
      have h1φ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc N => (1 : ℝ) - φ y) :=
        contDiff_const.sub hφ_smooth
      have hmul := norm_iteratedFDeriv_mul_le h1φ_smooth hhε_smooth x
        (n := k) (nat_le_top_enat k)
      refine le_trans hmul (Finset.sum_le_sum fun i _ => ?_)
      have htr : iteratedFDeriv ℝ (k - i) hε x =
          iteratedFDeriv ℝ (k - i) (fun z => (ε ^ 2 + ‖z‖ ^ 2) ^ (-α)) (x - t • σ) := by
        have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (k - i) (-(t • σ)) x
          (f := fun z => (ε ^ 2 + ‖z‖ ^ 2) ^ (-α))
        simpa [hε, sub_eq_add_neg] using this
      have hsq : ε ^ 2 ≤ ‖x - t • σ‖ ^ 2 := by nlinarith
      have hb_h := hM_le (k - i) (ε ^ 2) (x - t • σ) (pow_pos hε0 2) hsq
      have hrpow_le : ‖x - t • σ‖ ^ (-2 * α - ((k - i : ℕ) : ℝ)) ≤
          (δ / 2) ^ (-2 * α - ((k - i : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hfar
          (by linarith [Nat.cast_nonneg (α := ℝ) (k - i)])
      rw [htr]
      have h1 : (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => 1 - φ y) x‖ ≤
          (k.choose i : ℝ) * B i :=
        mul_le_mul_of_nonneg_left (hB_le i x) (Nat.cast_nonneg _)
      have h2 : ‖iteratedFDeriv ℝ (k - i) (fun z => (ε ^ 2 + ‖z‖ ^ 2) ^ (-α)) (x - t • σ)‖ ≤
          M (k - i) * (δ / 2) ^ (-2 * α - ((k - i : ℕ) : ℝ)) :=
        le_trans hb_h (mul_le_mul_of_nonneg_left hrpow_le (hM0 _))
      exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB0 i))
  set M0 : ℝ := (N : ℝ) ^ m * K (2 * m)
  set M2 : ℝ := (N : ℝ) ^ m * K (2 + 2 * m)
  set C0 : ℝ := if r = 0 then M0
    else (fracConst N (r / 2) / 2) * ∫ z : Euc N, secondDiffDom N r M0 M2 z
  have hC0_nn : 0 ≤ C0 := by
    simp only [C0]
    split_ifs with hr
    · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg N) m) (hK_nn _)
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      have hcpos : 0 < fracConst N (r / 2) / 2 :=
        div_pos (fracConst_pos (by linarith) (by linarith)) zero_lt_two
      refine mul_nonneg hcpos.le (integral_nonneg fun z => ?_)
      unfold secondDiffDom
      have hM0_nn : 0 ≤ M0 := mul_nonneg (pow_nonneg (Nat.cast_nonneg N) m) (hK_nn _)
      have hM2_nn : 0 ≤ M2 := mul_nonneg (pow_nonneg (Nat.cast_nonneg N) m) (hK_nn _)
      exact add_nonneg (Set.indicator_nonneg (fun w _ => by positivity) _)
        (Set.indicator_nonneg (fun w _ => by positivity) _)
  have hw_unif : ∀ t ∈ Set.Ioo (1 - δ / 2) 1,
      let wtilde : Euc N → ℝ := fun y => (1 - φ y) * ((1 - t) ^ 2 + ‖y - t • σ‖ ^ 2) ^ (-α)
      ContDiff ℝ (⊤ : ℕ∞) wtilde ∧
      (∀ y, |negLaplacian^[m] wtilde y| ≤ M0) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ (negLaplacian^[m] wtilde)) y‖ ≤ M2) := by
    intro t ht wtilde
    have hε0 : 0 < 1 - t := by linarith [ht.2]
    have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) wtilde :=
      (contDiff_const.sub hφ_smooth).mul
        ((contDiff_rpow_add_norm_sq (pow_pos hε0 2) (-α)).comp (contDiff_id.sub contDiff_const))
    refine ⟨hw_smooth, fun y => ?_, fun y => ?_⟩
    · have h1 := norm_iteratedFDeriv_negLaplacian_iterate_le m 0
        (contDiff_of_top_nat hw_smooth (0 + 2 * m)) y
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hw_deriv t ht (2 * m) y)
        (pow_nonneg (Nat.cast_nonneg N) m))
    · have h1 := norm_iteratedFDeriv_negLaplacian_iterate_le m 2
        (contDiff_of_top_nat hw_smooth (2 + 2 * m)) y
      rw [norm_fderiv_fderiv_eq]
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hw_deriv t ht (2 + 2 * m) y)
        (pow_nonneg (Nat.cast_nonneg N) m))
  refine ⟨C0, hC0_nn, ?_, ?_⟩
  · intro t ht
    have hε0 : 0 < 1 - t := by linarith [ht.2]
    obtain ⟨hw_smooth, hg0, hg2⟩ := hw_unif t ht
    set wtilde : Euc N → ℝ := fun y => (1 - φ y) * ((1 - t) ^ 2 + ‖y - t • σ‖ ^ 2) ^ (-α)
    have hfac : (fun y => (1 - φ y) * struweU s σ t y) = fun y => (1 - t) ^ α * wtilde y := by
      ext y; simp only [struweU, wtilde, α]
      rw [Real.div_rpow hε0.le (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
      ring
    refine ⟨(1 - t) ^ α * M0, (1 - t) ^ α * M2, fun y => ?_, fun y => ?_⟩
    · rw [hfac, negLaplacian_iterate_const_mul m _ (contDiff_of_top_nat hw_smooth _), abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hε0.le α)]
      exact mul_le_mul_of_nonneg_left (hg0 y) (Real.rpow_nonneg hε0.le α)
    · rw [hfac, negLaplacian_iterate_const_mul m _ (contDiff_of_top_nat hw_smooth _)]
      have hgm : ContDiff ℝ 2 (negLaplacian^[m] wtilde) :=
        contDiff_negLaplacian_iterate_nat m 2 (contDiff_of_top_nat hw_smooth _)
      rw [norm_fderiv_fderiv_const_mul _ hgm y, abs_of_nonneg (Real.rpow_nonneg hε0.le α)]
      exact mul_le_mul_of_nonneg_left (hg2 y) (Real.rpow_nonneg hε0.le α)
  · intro t ht x
    have hε0 : 0 < 1 - t := by linarith [ht.2]
    obtain ⟨hw_smooth, hg0, hg2⟩ := hw_unif t ht
    set wtilde : Euc N → ℝ := fun y => (1 - φ y) * ((1 - t) ^ 2 + ‖y - t • σ‖ ^ 2) ^ (-α)
    have hfac : (fun y => (1 - φ y) * struweU s σ t y) = fun y => (1 - t) ^ α * wtilde y := by
      ext y; simp only [struweU, wtilde, α]
      rw [Real.div_rpow hε0.le (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
      ring
    rw [hfac, fracLapHalf_const_mul _ hw_smooth x, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hε0.le α), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε0.le α)
    unfold fracLapHalf
    have hgm : ContDiff ℝ 2 (negLaplacian^[m] wtilde) :=
      contDiff_negLaplacian_iterate_nat m 2 (contDiff_of_top_nat hw_smooth _)
    exact abs_fracLapHalfStep_le hN hr0 hr2 hgm hg0 hg2 x

lemma negLaplacian_one_add_norm_sq_rpow {N : ℕ} (β : ℝ) (x : Euc N) :
    negLaplacian (fun y : Euc N => (1 + ‖y‖ ^ 2) ^ (-β)) x =
      (2 * β * ((N : ℝ) - 2 * β - 2)) * (1 + ‖x‖ ^ 2) ^ (-(β + 1)) +
        (4 * β * (β + 1)) * (1 + ‖x‖ ^ 2) ^ (-(β + 2)) := by
  unfold negLaplacian
  have hterm : ∀ i : Fin N,
      deriv (fun t : ℝ => deriv (fun τ : ℝ =>
        (1 + ‖x + τ • EuclideanSpace.single i 1‖ ^ 2) ^ (-β)) t) 0 =
      -2 * β * (1 + ‖x‖ ^ 2) ^ (-(β + 1)) +
        4 * β * (β + 1) * (x i) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-(β + 2)) := by
    intro i
    set e := EuclideanSpace.single i (1 : ℝ)
    have hsq : ∀ τ : ℝ, ‖x + τ • e‖ ^ 2 = ‖x‖ ^ 2 + 2 * (x i) * τ + τ ^ 2 := by
      intro τ
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin N, ‖(x + τ • e) j‖ ^ 2 =
          ‖x j‖ ^ 2 + if j = i then 2 * (x i) * τ + τ ^ 2 else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [e, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
            ↓reduceIte, smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs]
          ring
        · simp only [e, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
            hj, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
      simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    simp_rw [hsq]
    have hpos : ∀ τ : ℝ, 0 < 1 + (‖x‖ ^ 2 + 2 * (x i) * τ + τ ^ 2) := by
      intro τ
      rw [← hsq τ]
      positivity
    have hd1 : ∀ t : ℝ,
        deriv (fun τ : ℝ => (1 + (‖x‖ ^ 2 + 2 * (x i) * τ + τ ^ 2)) ^ (-β)) t =
          (-β) * (1 + (‖x‖ ^ 2 + 2 * (x i) * t + t ^ 2)) ^ (-β - 1) *
            (2 * (x i) + 2 * t) := by
      intro t
      have hbase : HasDerivAt (fun τ : ℝ => 1 + (‖x‖ ^ 2 + 2 * (x i) * τ + τ ^ 2))
          (2 * (x i) + 2 * t) t := by
        have h1 : HasDerivAt (fun τ : ℝ => 2 * (x i) * τ) (2 * (x i)) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * (x i))
        have h2 : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        simpa using ((h1.const_add (‖x‖ ^ 2)).add h2).const_add 1
      have hpow := (hbase.rpow_const (Or.inl (ne_of_gt (hpos t))) (p := -β))
      simpa [mul_assoc, mul_comm, mul_left_comm] using hpow.deriv
    simp_rw [hd1]
    have hbase0 : HasDerivAt (fun τ : ℝ => 1 + (‖x‖ ^ 2 + 2 * (x i) * τ + τ ^ 2))
        (2 * (x i)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => 2 * (x i) * τ) (2 * (x i)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (x i))
      have h2 : HasDerivAt (fun τ : ℝ => τ ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      simpa using ((h1.const_add (‖x‖ ^ 2)).add h2).const_add 1
    have hpow0 := (hbase0.rpow_const (Or.inl (ne_of_gt (hpos 0))) (p := -β - 1)).const_mul (-β)
    have hlin0 : HasDerivAt (fun τ : ℝ => 2 * (x i) + 2 * τ) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * (x i))
    have hprod := (hpow0.mul hlin0).deriv
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at hprod
    change deriv ((fun y => -β * (1 + (‖x‖ ^ 2 + 2 * (x i) * y + y ^ 2)) ^ (-β - 1)) *
      (fun τ => 2 * (x i) + 2 * τ)) 0 = _
    rw [hprod]
    have he1 : -β - 1 = -(β + 1) := by ring
    have he2 : -(β + 1) - 1 = -(β + 2) := by ring
    rw [he1, he2]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_sq : (∑ i : Fin N, (x i) ^ 2) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum_sq]
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hsplit : ‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-(β + 2)) =
      (1 + ‖x‖ ^ 2) ^ (-(β + 1)) - (1 + ‖x‖ ^ 2) ^ (-(β + 2)) := by
    have h1 : (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(β + 2)) = (1 + ‖x‖ ^ 2) ^ (-(β + 1)) := by
      calc (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(β + 2))
          = (1 + ‖x‖ ^ 2) ^ (1 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(β + 2)) := by rw [Real.rpow_one]
        _ = (1 + ‖x‖ ^ 2) ^ ((1 : ℝ) + -(β + 2)) := (Real.rpow_add hpos _ _).symm
        _ = (1 + ‖x‖ ^ 2) ^ (-(β + 1)) := by congr 1; ring
    linarith
  calc -((N : ℝ) * (-2 * β * (1 + ‖x‖ ^ 2) ^ (-(β + 1))) +
          4 * β * (β + 1) * ‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-(β + 2)))
      = 2 * β * (N : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(β + 1)) -
          4 * β * (β + 1) * (‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-(β + 2))) := by ring
    _ = 2 * β * (N : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(β + 1)) -
          4 * β * (β + 1) * ((1 + ‖x‖ ^ 2) ^ (-(β + 1)) - (1 + ‖x‖ ^ 2) ^ (-(β + 2))) := by
        rw [hsplit]
    _ = 2 * β * ((N : ℝ) - 2 * β - 2) * (1 + ‖x‖ ^ 2) ^ (-(β + 1)) +
          4 * β * (β + 1) * (1 + ‖x‖ ^ 2) ^ (-(β + 2)) := by ring

lemma negLaplacian_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Euc N → ℝ)
    (hf : ∀ j ∈ s, ContDiff ℝ 2 (f j)) (x : Euc N) :
    negLaplacian (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, negLaplacian (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold negLaplacian; simp
  | insert a s ha ih =>
    have hfa : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ j ∈ s, ContDiff ℝ 2 (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_cd : ContDiff ℝ 2 (fun y => ∑ j ∈ s, f j y) := ContDiff.sum hfs
    have heq : (fun y => ∑ j ∈ insert a s, f j y) = fun y => f a y + ∑ j ∈ s, f j y := by
      ext y; exact Finset.sum_insert ha
    rw [heq, negLaplacian_add hfa hsum_cd x, ih hfs, Finset.sum_insert ha]

lemma negLaplacian_iterate_bubble_repr {N : ℕ} (m : ℕ) (α : ℝ) :
    ∃ coeffs : Fin (m + 1) → ℝ, ∀ x : Euc N,
      negLaplacian^[m] (fun y : Euc N => (1 + ‖y‖ ^ 2) ^ (-α)) x =
        ∑ j : Fin (m + 1), coeffs j * (1 + ‖x‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ))) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun x => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    let d1 : Fin (m + 2) → ℝ := fun k =>
      if hk : (k : ℕ) < m + 1 then
        c ⟨k, hk⟩ * (2 * (α + m + k) * ((N : ℝ) - 2 * (α + m + k) - 2))
      else 0
    let d2 : Fin (m + 2) → ℝ := fun k =>
      if hk : 0 < (k : ℕ) then
        c ⟨k - 1, by omega⟩ * (4 * (α + m + (k - 1 : ℕ)) * (α + m + (k - 1 : ℕ) + 1))
      else 0
    refine ⟨fun k => d1 k + d2 k, fun x => ?_⟩
    rw [Function.iterate_succ_apply']
    have hfn : negLaplacian^[m] (fun y : Euc N => (1 + ‖y‖ ^ 2) ^ (-α)) =
        fun y => ∑ j : Fin (m + 1), c j * (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ))) :=
      funext hc
    rw [hfn, negLaplacian_sum Finset.univ
      (fun j y => c j * (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ))))
      (fun j _ => contDiff_const.mul
        (contDiff_of_top_nat (contDiff_rpow_add_norm_sq zero_lt_one _) 2))]
    have hstep : ∀ j : Fin (m + 1),
        negLaplacian (fun y => c j * (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))) x =
          c j * (2 * (α + m + j) * ((N : ℝ) - 2 * (α + m + j) - 2)) *
            (1 + ‖x‖ ^ 2) ^ (-(α + ((m + 1 : ℕ) : ℝ) + (j : ℝ))) +
          c j * (4 * (α + m + j) * (α + m + j + 1)) *
            (1 + ‖x‖ ^ 2) ^ (-(α + ((m + 1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ))) := by
      intro j
      rw [negLaplacian_const_mul (c j)
          (contDiff_of_top_nat (contDiff_rpow_add_norm_sq zero_lt_one _) 2),
        negLaplacian_one_add_norm_sq_rpow]
      have he1 : -(α + (m : ℝ) + (j : ℝ) + 1) = -(α + ((m + 1 : ℕ) : ℝ) + (j : ℝ)) := by
        push_cast; ring
      have he2 : -(α + (m : ℝ) + (j : ℝ) + 2) =
          -(α + ((m + 1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ)) := by
        push_cast; ring
      rw [he1, he2]; ring
    simp_rw [hstep, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [Fin.sum_univ_castSucc]
      have hlast : d1 (Fin.last (m + 1)) = 0 := by simp [d1]
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [d1, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
    · conv_rhs => rw [Fin.sum_univ_succ]
      have hzero : d2 0 = 0 := by simp [d2]
      rw [hzero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [d2, Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

lemma bubble_iterated_decay {N : ℕ} {s : ℝ} (_hs0 : 0 < s) (hsN : s < (N : ℝ) / 2) :
    let m := ⌊s / 2⌋₊
    let r := s - 2 * (m : ℝ)
    let p := (N : ℝ) - s - r
    ∃ C0 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C2 ∧
      (∀ x : Euc N, |negLaplacian^[m] (bubbleU s) x| ≤ C0 * (1 + ‖x‖) ^ (-p)) ∧
      (∀ x : Euc N, ‖fderiv ℝ (fderiv ℝ (negLaplacian^[m] (bubbleU s))) x‖ ≤
        C2 * (1 + ‖x‖) ^ (-(p + 2))) := by
  intro m r p
  set α : ℝ := ((N : ℝ) - 2 * s) / 2
  have hα : 0 < α := by simp only [α]; linarith
  have hp_eq : 2 * (α + (m : ℝ)) = p := by simp only [α, p, r]; ring
  obtain ⟨c, hc⟩ := negLaplacian_iterate_bubble_repr (N := N) m α
  have hfn : negLaplacian^[m] (bubbleU (N := N) s) =
      fun y => ∑ j : Fin (m + 1), c j * (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ))) :=
    funext hc
  have h0 : ∀ j : Fin (m + 1), ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Euc N,
      ‖iteratedFDeriv ℝ 0 (fun y : Euc N => (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))) x‖ ≤
        A * (1 + ‖x‖) ^ (-(2 * (α + (m : ℝ) + (j : ℝ)) + (0 : ℕ))) :=
    fun j => exists_bound_iteratedFDeriv_one_add_norm_sq (by positivity) 0
  have h2 : ∀ j : Fin (m + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Euc N,
      ‖iteratedFDeriv ℝ 2 (fun y : Euc N => (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))) x‖ ≤
        B * (1 + ‖x‖) ^ (-(2 * (α + (m : ℝ) + (j : ℝ)) + (2 : ℕ))) :=
    fun j => exists_bound_iteratedFDeriv_one_add_norm_sq (by positivity) 2
  choose A hA0 hA_le using h0
  choose B hB0 hB_le using h2
  refine ⟨∑ j : Fin (m + 1), |c j| * A j, ∑ j : Fin (m + 1), |c j| * B j,
    Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hA0 j)),
    Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hB0 j)), ?_, ?_⟩
  · intro x
    rw [hfn, Finset.sum_mul]
    calc |∑ j : Fin (m + 1), c j * (1 + ‖x‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))|
        ≤ ∑ j : Fin (m + 1), |c j * (1 + ‖x‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (m + 1), |c j| * A j * (1 + ‖x‖) ^ (-p) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hAj := hA_le j x
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, add_zero] at hAj
          have hmon : (1 + ‖x‖) ^ (-(2 * (α + (m : ℝ) + (j : ℝ)))) ≤ (1 + ‖x‖) ^ (-p) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x])
              (by rw [← hp_eq]; linarith [Nat.cast_nonneg (α := ℝ) j.1])
          calc |c j| * |(1 + ‖x‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))|
              ≤ |c j| * (A j * (1 + ‖x‖) ^ (-(2 * (α + (m : ℝ) + (j : ℝ))))) :=
                mul_le_mul_of_nonneg_left hAj (abs_nonneg _)
            _ ≤ |c j| * (A j * (1 + ‖x‖) ^ (-p)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmon (hA0 j)) (abs_nonneg _)
            _ = |c j| * A j * (1 + ‖x‖) ^ (-p) := by ring
  · intro x
    rw [norm_fderiv_fderiv_eq, hfn, Finset.sum_mul]
    set fj : Fin (m + 1) → Euc N → ℝ := fun j y =>
      c j * (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))
    have hsum : iteratedFDeriv ℝ 2 (fun y => ∑ j : Fin (m + 1), fj j y) x =
        ∑ j : Fin (m + 1), iteratedFDeriv ℝ 2 (fj j) x := by
      have hcd : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), ContDiff ℝ (2 : ℕ) (fj j) :=
        fun j _ => contDiff_const.mul
          (contDiff_of_top_nat (contDiff_rpow_add_norm_sq zero_lt_one _) 2)
      have := congr_fun (iteratedFDeriv_sum (u := Finset.univ) (f := fj) (i := 2) hcd) x
      simpa using this
    change ‖iteratedFDeriv ℝ 2 (fun y => ∑ j : Fin (m + 1), fj j y) x‖ ≤ _
    rw [hsum]
    calc ‖∑ j : Fin (m + 1), iteratedFDeriv ℝ 2 (fj j) x‖
        ≤ ∑ j : Fin (m + 1), ‖iteratedFDeriv ℝ 2 (fj j) x‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (m + 1), |c j| * B j * (1 + ‖x‖) ^ (-(p + 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hcdj : ContDiff ℝ 2
              (fun y : Euc N => (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))) :=
            contDiff_of_top_nat (contDiff_rpow_add_norm_sq zero_lt_one _) 2
          have hsmul : ‖iteratedFDeriv ℝ 2 (fj j) x‖ =
              |c j| * ‖iteratedFDeriv ℝ 2
                (fun y : Euc N => (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))) x‖ := by
            rw [← norm_fderiv_fderiv_eq, ← norm_fderiv_fderiv_eq]
            exact norm_fderiv_fderiv_const_mul (c j) hcdj x
          rw [hsmul]
          have hBj := hB_le j x
          have hmon : (1 + ‖x‖) ^ (-(2 * (α + (m : ℝ) + (j : ℝ)) + (2 : ℕ))) ≤
              (1 + ‖x‖) ^ (-(p + 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x])
              (by rw [← hp_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j.1])
          calc |c j| * ‖iteratedFDeriv ℝ 2
                  (fun y => (1 + ‖y‖ ^ 2) ^ (-(α + (m : ℝ) + (j : ℝ)))) x‖
              ≤ |c j| * (B j * (1 + ‖x‖) ^ (-(2 * (α + (m : ℝ) + (j : ℝ)) + (2 : ℕ)))) :=
                mul_le_mul_of_nonneg_left hBj (abs_nonneg _)
            _ ≤ |c j| * (B j * (1 + ‖x‖) ^ (-(p + 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmon (hB0 j)) (abs_nonneg _)
            _ = |c j| * B j * (1 + ‖x‖) ^ (-(p + 2)) := by ring

lemma fracLapHalfStep_decay_large_norm {N : ℕ} (hN : 1 ≤ N) {r p C0 C2 : ℝ}
    (hr0 : 0 < r) (hr2 : r < 2) (hp0 : 0 < p) (hpN : p < (N : ℝ))
    (hC0 : 0 ≤ C0) (hC2 : 0 ≤ C2)
    {g : Euc N → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : ∀ y, |g y| ≤ C0 * (1 + ‖y‖) ^ (-p))
    (hg2 : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C2 * (1 + ‖y‖) ^ (-(p + 2)))
    {x : Euc N} (hx : 2 ≤ ‖x‖) :
    |fracLapHalfStep r g x| ≤
      (fracConst N (r / 2) / 2) *
        (2 * C2 * (∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-((N : ℝ) + r - 2))) +
          4 * C0 * (∫ w in (Metric.ball (0 : Euc N) 1)ᶜ, ‖w‖ ^ (-((N : ℝ) + r))) +
          2 * C0 * (∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p))) *
        (‖x‖ / 2) ^ (-(p + r)) := by
  have hg0_unif : ∀ y, |g y| ≤ C0 := fun y => by
    have h1 : (1 + ‖y‖) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
    nlinarith [hg0 y]
  have hg2_unif : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C2 := fun y => by
    have h1 : (1 + ‖y‖) ^ (-(p + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
    nlinarith [hg2 y]
  set R : ℝ := ‖x‖ / 2
  have hR : 1 ≤ R := by simp only [R]; linarith
  have hR0 : 0 < R := by linarith
  unfold fracLapHalfStep
  rw [if_neg hr0.ne']
  have hcpos : 0 < fracConst N (r / 2) / 2 :=
    div_pos (fracConst_pos (by linarith) (by linarith)) zero_lt_two
  rw [abs_mul, abs_neg, abs_of_pos hcpos, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hcpos.le
  set F : Euc N → ℝ := fun z => (g (x + z) + g (x - z) - 2 * g x) / ‖z‖ ^ ((N : ℝ) + r)
  have hF_int : Integrable F :=
    integrable_second_diff_div_norm hN hr0 hr2 hg hg0_unif hg2_unif x
  have hsplit : ∫ z, ‖F z‖ =
      (∫ z in Metric.ball 0 R, ‖F z‖) + ∫ z in (Metric.ball 0 R)ᶜ, ‖F z‖ := by
    rw [← integral_add_compl measurableSet_ball hF_int.norm]
  have hreg1 : ∫ z in Metric.ball (0 : Euc N) R, ‖F z‖ ≤
      2 * C2 * R ^ (-(p + r)) * ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-((N : ℝ) + r - 2)) := by
    have hdom1 : ∀ z ∈ Metric.ball (0 : Euc N) R,
        ‖F z‖ ≤ (2 * C2 * R ^ (-(p + 2))) * ‖z‖ ^ (-((N : ℝ) + r - 2)) := by
      intro z hz
      have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      by_cases hz0 : z = 0
      · subst hz0
        simp only [F, add_zero, sub_zero, norm_zero]
        have : g x + g x - 2 * g x = 0 := by ring
        rw [this, zero_div, norm_zero]; positivity
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
        have hsd : |g (x + z) + g (x - z) - 2 * g x| ≤
            2 * (C2 * R ^ (-(p + 2))) * ‖z‖ ^ 2 := by
          refine abs_second_diff_le hg (by positivity) fun τ hτ => ?_
          have hnorm_ge : R ≤ ‖x + τ • z‖ := by
            have h1 : ‖x‖ ≤ ‖x + τ • z‖ + ‖τ • z‖ := by
              have := norm_add_le (x + τ • z) (-(τ • z))
              simpa [norm_neg] using this
            have h2 : ‖τ • z‖ ≤ ‖z‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              have : |τ| ≤ 1 := abs_le.2 hτ
              nlinarith [norm_nonneg z]
            linarith [show ‖x‖ = 2 * R by simp only [R]; ring]
          have hmon : (1 + ‖x + τ • z‖) ^ (-(p + 2)) ≤ R ^ (-(p + 2)) :=
            Real.rpow_le_rpow_of_nonpos hR0 (by linarith) (by linarith)
          exact le_trans (hg2 _) (mul_le_mul_of_nonneg_left hmon hC2)
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
        calc |g (x + z) + g (x - z) - 2 * g x| / ‖z‖ ^ ((N : ℝ) + r)
            ≤ (2 * (C2 * R ^ (-(p + 2))) * ‖z‖ ^ 2) / ‖z‖ ^ ((N : ℝ) + r) :=
              div_le_div_of_nonneg_right hsd (Real.rpow_nonneg (norm_nonneg z) _)
          _ = 2 * C2 * R ^ (-(p + 2)) * ‖z‖ ^ (-((N : ℝ) + r - 2)) := by
              rw [mul_div_assoc, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_sub hzpos]
              ring_nf
    have hint1 : IntegrableOn (fun z : Euc N =>
        (2 * C2 * R ^ (-(p + 2))) * ‖z‖ ^ (-((N : ℝ) + r - 2))) (Metric.ball 0 R) :=
      (integrableOn_ball_norm_rpow hN (by linarith : (N : ℝ) + r - 2 < (N : ℝ))).const_mul _
    calc ∫ z in Metric.ball (0 : Euc N) R, ‖F z‖
        ≤ ∫ z in Metric.ball (0 : Euc N) R,
            (2 * C2 * R ^ (-(p + 2))) * ‖z‖ ^ (-((N : ℝ) + r - 2)) :=
          setIntegral_mono_on hF_int.norm.integrableOn hint1 measurableSet_ball hdom1
      _ = (2 * C2 * R ^ (-(p + 2))) *
            (R ^ ((N : ℝ) - ((N : ℝ) + r - 2)) *
              ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-((N : ℝ) + r - 2))) := by
          rw [integral_const_mul, setIntegral_ball_norm_rpow_eq hR0]
      _ = 2 * C2 * R ^ (-(p + r)) *
            ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-((N : ℝ) + r - 2)) := by
          rw [← mul_assoc, mul_assoc (2 * C2), ← Real.rpow_add hR0]
          congr 3; ring
  set G1 : Euc N → ℝ := fun z => 4 * C0 * R ^ (-p) * ‖z‖ ^ (-((N : ℝ) + r))
  set G2 : Euc N → ℝ := fun z => R ^ (-((N : ℝ) + r)) *
    (Metric.ball (0 : Euc N) R).indicator (fun y => C0 * ‖y‖ ^ (-p)) (x + z)
  set G3 : Euc N → ℝ := fun z => R ^ (-((N : ℝ) + r)) *
    (Metric.ball (0 : Euc N) R).indicator (fun y => C0 * ‖y‖ ^ (-p)) (x - z)
  have hG1_int : IntegrableOn G1 (Metric.ball 0 R)ᶜ :=
    (integrableOn_compl_ball_norm_rpow (by linarith : (N : ℝ) < (N : ℝ) + r) hR0).const_mul _
  have hG2_int_univ : Integrable G2 := by
    have h0 : Integrable ((Metric.ball (0 : Euc N) R).indicator (fun y => C0 * ‖y‖ ^ (-p))) := by
      rw [integrable_indicator_iff measurableSet_ball]
      exact (integrableOn_ball_norm_rpow hN hpN).const_mul C0
    exact (h0.comp_add_left x).const_mul _
  have hG3_int_univ : Integrable G3 := by
    have h0 : Integrable ((Metric.ball (0 : Euc N) R).indicator (fun y => C0 * ‖y‖ ^ (-p))) := by
      rw [integrable_indicator_iff measurableSet_ball]
      exact (integrableOn_ball_norm_rpow hN hpN).const_mul C0
    exact (h0.comp_sub_left x).const_mul _
  have hdom23 : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : Euc N) R)ᶜ,
      ‖F z‖ ≤ G1 z + G2 z + G3 z := by
    have _ : Nontrivial (Euc N) := by
      refine ⟨⟨0, EuclideanSpace.single ⟨0, hN⟩ 1, ?_⟩⟩
      intro h
      have := congr_arg (fun v : Euc N => v ⟨0, hN⟩) h
      simp at this
    have hsing : ∀ c : Euc N, volume ({c} : Set (Euc N)) = 0 := fun c => measure_singleton c
    have hne1 : ∀ᵐ z : Euc N, z ≠ -x := by
      rw [ae_iff]
      have : {z : Euc N | ¬z ≠ -x} = {-x} := by ext z; simp
      rw [this]; exact hsing (-x)
    have hne2 : ∀ᵐ z : Euc N, z ≠ x := by
      rw [ae_iff]
      have : {z : Euc N | ¬z ≠ x} = {x} := by ext z; simp
      rw [this]; exact hsing x
    filter_upwards [ae_restrict_mem measurableSet_ball.compl,
      ae_restrict_of_ae hne1, ae_restrict_of_ae hne2] with z hz hzx1 hzx2
    have hzR : R ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz_inv : ‖z‖ ^ (-((N : ℝ) + r)) ≤ R ^ (-((N : ℝ) + r)) :=
      Real.rpow_le_rpow_of_nonpos hR0 hzR (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hgx : |g x| ≤ C0 * R ^ (-p) :=
      le_trans (hg0 x) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR0
          (by linarith [show ‖x‖ = 2 * R by simp only [R]; ring]) (by linarith)) hC0)
    have hpt : ∀ y : Euc N, y ≠ 0 →
        |g y| * ‖z‖ ^ (-((N : ℝ) + r)) ≤
          C0 * R ^ (-p) * ‖z‖ ^ (-((N : ℝ) + r)) +
            R ^ (-((N : ℝ) + r)) *
              (Metric.ball (0 : Euc N) R).indicator (fun w => C0 * ‖w‖ ^ (-p)) y := by
      intro y hy0
      by_cases hy : y ∈ Metric.ball (0 : Euc N) R
      · rw [Set.indicator_of_mem hy]
        have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
        have hgy : |g y| ≤ C0 * ‖y‖ ^ (-p) :=
          le_trans (hg0 y) (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hypos (by linarith) (by linarith)) hC0)
        have h1 : |g y| * ‖z‖ ^ (-((N : ℝ) + r)) ≤ R ^ (-((N : ℝ) + r)) * (C0 * ‖y‖ ^ (-p)) := by
          calc |g y| * ‖z‖ ^ (-((N : ℝ) + r))
              ≤ (C0 * ‖y‖ ^ (-p)) * R ^ (-((N : ℝ) + r)) :=
                mul_le_mul hgy hz_inv (Real.rpow_nonneg (norm_nonneg z) _) (by positivity)
            _ = R ^ (-((N : ℝ) + r)) * (C0 * ‖y‖ ^ (-p)) := mul_comm _ _
        have h2 : 0 ≤ C0 * R ^ (-p) * ‖z‖ ^ (-((N : ℝ) + r)) := by positivity
        linarith
      · rw [Set.indicator_of_notMem hy, mul_zero, add_zero]
        have hyR : R ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hgy : |g y| ≤ C0 * R ^ (-p) :=
          le_trans (hg0 y) (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hR0 (by linarith) (by linarith)) hC0)
        exact mul_le_mul_of_nonneg_right hgy (Real.rpow_nonneg (norm_nonneg z) _)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg z)]
    have htri : |g (x + z) + g (x - z) - 2 * g x| ≤ |g (x + z)| + |g (x - z)| + 2 * |g x| := by
      have h1 := abs_sub (g (x + z) + g (x - z)) (2 * g x)
      have h2 := abs_add_le (g (x + z)) (g (x - z))
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h1
      linarith
    have hxz1 : x + z ≠ 0 := by
      intro h; apply hzx1; exact eq_neg_of_add_eq_zero_right h
    have hxz2 : x - z ≠ 0 := by
      intro h; apply hzx2; exact (sub_eq_zero.1 h).symm
    calc |g (x + z) + g (x - z) - 2 * g x| * ‖z‖ ^ (-((N : ℝ) + r))
        ≤ (|g (x + z)| + |g (x - z)| + 2 * |g x|) * ‖z‖ ^ (-((N : ℝ) + r)) :=
          mul_le_mul_of_nonneg_right htri (Real.rpow_nonneg (norm_nonneg z) _)
      _ = |g (x + z)| * ‖z‖ ^ (-((N : ℝ) + r)) + |g (x - z)| * ‖z‖ ^ (-((N : ℝ) + r)) +
            2 * |g x| * ‖z‖ ^ (-((N : ℝ) + r)) := by ring
      _ ≤ (C0 * R ^ (-p) * ‖z‖ ^ (-((N : ℝ) + r)) + G2 z) +
            (C0 * R ^ (-p) * ‖z‖ ^ (-((N : ℝ) + r)) + G3 z) +
            2 * (C0 * R ^ (-p)) * ‖z‖ ^ (-((N : ℝ) + r)) := by
          have := hpt (x + z) hxz1
          have := hpt (x - z) hxz2
          have : 2 * |g x| * ‖z‖ ^ (-((N : ℝ) + r)) ≤
              2 * (C0 * R ^ (-p)) * ‖z‖ ^ (-((N : ℝ) + r)) := by gcongr
          linarith
      _ = G1 z + G2 z + G3 z := by simp only [G1]; ring
  have hG2_int_val : ∫ z, G2 z =
      C0 * R ^ (-(p + r)) * ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p) := by
    simp only [G2, integral_const_mul]
    rw [integral_add_left_eq_self, integral_indicator measurableSet_ball,
      integral_const_mul, setIntegral_ball_norm_rpow_eq hR0]
    have hpow : R ^ (-((N : ℝ) + r)) * R ^ ((N : ℝ) - p) = R ^ (-(p + r)) := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    calc R ^ (-((N : ℝ) + r)) *
          (C0 * (R ^ ((N : ℝ) - p) * ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p)))
        = C0 * (R ^ (-((N : ℝ) + r)) * R ^ ((N : ℝ) - p)) *
            ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p) := by ring
      _ = C0 * R ^ (-(p + r)) * ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p) := by rw [hpow]
  have hG3_int_val : ∫ z, G3 z =
      C0 * R ^ (-(p + r)) * ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p) := by
    simp only [G3, integral_const_mul]
    rw [integral_sub_left_eq_self, integral_indicator measurableSet_ball,
      integral_const_mul, setIntegral_ball_norm_rpow_eq hR0]
    have hpow : R ^ (-((N : ℝ) + r)) * R ^ ((N : ℝ) - p) = R ^ (-(p + r)) := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    calc R ^ (-((N : ℝ) + r)) *
          (C0 * (R ^ ((N : ℝ) - p) * ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p)))
        = C0 * (R ^ (-((N : ℝ) + r)) * R ^ ((N : ℝ) - p)) *
            ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p) := by ring
      _ = C0 * R ^ (-(p + r)) * ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p) := by rw [hpow]
  have hG1_int_val : ∫ z in (Metric.ball (0 : Euc N) R)ᶜ, G1 z =
      4 * C0 * R ^ (-(p + r)) * ∫ w in (Metric.ball (0 : Euc N) 1)ᶜ, ‖w‖ ^ (-((N : ℝ) + r)) := by
    simp only [G1, integral_const_mul, setIntegral_compl_ball_norm_rpow_eq hR0]
    rw [← mul_assoc, mul_assoc (4 * C0), ← Real.rpow_add hR0]
    congr 3; ring
  have hreg23 : ∫ z in (Metric.ball (0 : Euc N) R)ᶜ, ‖F z‖ ≤
      4 * C0 * R ^ (-(p + r)) *
        (∫ w in (Metric.ball (0 : Euc N) 1)ᶜ, ‖w‖ ^ (-((N : ℝ) + r))) +
      2 * C0 * R ^ (-(p + r)) *
        (∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p)) := by
    have hsum12 : IntegrableOn (fun z => G1 z + G2 z) (Metric.ball (0 : Euc N) R)ᶜ :=
      hG1_int.add hG2_int_univ.integrableOn
    calc ∫ z in (Metric.ball (0 : Euc N) R)ᶜ, ‖F z‖
        ≤ ∫ z in (Metric.ball (0 : Euc N) R)ᶜ, (G1 z + G2 z + G3 z) :=
          integral_mono_ae hF_int.norm.integrableOn
            (hsum12.add hG3_int_univ.integrableOn) hdom23
      _ = (∫ z in (Metric.ball (0 : Euc N) R)ᶜ, (G1 z + G2 z)) +
            (∫ z in (Metric.ball (0 : Euc N) R)ᶜ, G3 z) :=
          integral_add hsum12 hG3_int_univ.integrableOn
      _ = (∫ z in (Metric.ball (0 : Euc N) R)ᶜ, G1 z) +
            (∫ z in (Metric.ball (0 : Euc N) R)ᶜ, G2 z) +
            (∫ z in (Metric.ball (0 : Euc N) R)ᶜ, G3 z) := by
          rw [integral_add hG1_int hG2_int_univ.integrableOn]
      _ ≤ (∫ z in (Metric.ball (0 : Euc N) R)ᶜ, G1 z) + (∫ z, G2 z) + (∫ z, G3 z) := by
          have h2 := setIntegral_le_integral (s := (Metric.ball (0 : Euc N) R)ᶜ) hG2_int_univ
            (Eventually.of_forall fun z => by
              simp only [G2]
              exact mul_nonneg (Real.rpow_nonneg hR0.le _)
                (Set.indicator_nonneg (fun w _ => by positivity) _))
          have h3 := setIntegral_le_integral (s := (Metric.ball (0 : Euc N) R)ᶜ) hG3_int_univ
            (Eventually.of_forall fun z => by
              simp only [G3]
              exact mul_nonneg (Real.rpow_nonneg hR0.le _)
                (Set.indicator_nonneg (fun w _ => by positivity) _))
          linarith
      _ = _ := by rw [hG1_int_val, hG2_int_val, hG3_int_val]; ring
  calc |∫ z, F z| = ‖∫ z, F z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖F z‖ := norm_integral_le_integral_norm F
    _ = (∫ z in Metric.ball 0 R, ‖F z‖) + ∫ z in (Metric.ball 0 R)ᶜ, ‖F z‖ := hsplit
    _ ≤ _ := by linarith

lemma integrable_sq_fracLapHalf_bubbleU {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs0 : 0 < s) (hsN : s < (N : ℝ) / 2) :
    Integrable (fun y : Euc N => (fracLapHalf s (bubbleU s) y) ^ 2) ∧
      Continuous (fracLapHalf s (bubbleU (N := N) s)) := by
  set m := ⌊s / 2⌋₊
  set r := s - 2 * (m : ℝ)
  set p := (N : ℝ) - s - r
  have ⟨hr0, hr2⟩ := floor_half_rem hs0
  have hrm : r ≤ s := by
    have : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
    linarith
  have hp0 : 0 < p := by simp only [p]; linarith
  obtain ⟨C0, C2, hC0, hC2, hg0, hg2⟩ := bubble_iterated_decay (N := N) hs0 hsN
  set g := negLaplacian^[m] (bubbleU (N := N) s)
  have hg_smooth : ContDiff ℝ 2 g :=
    contDiff_negLaplacian_iterate_nat m 2 (contDiff_of_top_nat (contDiff_bubbleU s) _)
  have hg0_unif : ∀ y, |g y| ≤ C0 := fun y => by
    have h1 : (1 + ‖y‖) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
    nlinarith [hg0 y]
  have hg2_unif : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C2 := fun y => by
    have h1 : (1 + ‖y‖) ^ (-(p + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
    nlinarith [hg2 y]
  have hcont : Continuous (fracLapHalf s (bubbleU (N := N) s)) :=
    continuous_fracLapHalfStep hN hr0 hr2 hg_smooth hg0_unif hg2_unif
  refine ⟨?_, hcont⟩
  have hdecay : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Euc N,
      |fracLapHalf s (bubbleU s) y| ≤ K * (1 + ‖y‖) ^ (-((N : ℝ) - s)) := by
    by_cases hr : r = 0
    · refine ⟨C0, hC0, fun y => ?_⟩
      change |fracLapHalfStep r g y| ≤ _
      rw [fracLapHalfStep, if_pos hr]
      have : p = (N : ℝ) - s := by simp [p, hr]
      rw [← this]; exact hg0 y
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      have hpN : p < (N : ℝ) := by simp only [p]; linarith
      obtain ⟨M1, hM1⟩ := ((isCompact_closedBall (0 : Euc N) 2).image hcont.norm).bddAbove
      set D := (fracConst N (r / 2) / 2) *
        (2 * C2 * (∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-((N : ℝ) + r - 2))) +
          4 * C0 * (∫ w in (Metric.ball (0 : Euc N) 1)ᶜ, ‖w‖ ^ (-((N : ℝ) + r))) +
          2 * C0 * (∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p)))
      have hD : 0 ≤ D := by
        have hc : 0 < fracConst N (r / 2) / 2 :=
          div_pos (fracConst_pos (by linarith) (by linarith)) zero_lt_two
        have hi1 : 0 ≤ ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-((N : ℝ) + r - 2)) :=
          integral_nonneg (fun w => Real.rpow_nonneg (norm_nonneg w) _)
        have hi2 : 0 ≤ ∫ w in (Metric.ball (0 : Euc N) 1)ᶜ, ‖w‖ ^ (-((N : ℝ) + r)) :=
          integral_nonneg (fun w => Real.rpow_nonneg (norm_nonneg w) _)
        have hi3 : 0 ≤ ∫ w in Metric.ball (0 : Euc N) 1, ‖w‖ ^ (-p) :=
          integral_nonneg (fun w => Real.rpow_nonneg (norm_nonneg w) _)
        positivity
      set K := max (max M1 0 * (3 : ℝ) ^ ((N : ℝ) - s)) (D * (3 : ℝ) ^ ((N : ℝ) - s))
      refine ⟨K, le_trans (by positivity) (le_max_left _ _), fun y => ?_⟩
      by_cases hy : ‖y‖ ≤ 2
      · have hy_mem : y ∈ Metric.closedBall (0 : Euc N) 2 := by
          simpa [Metric.mem_closedBall] using hy
        have hb1 : |fracLapHalf s (bubbleU s) y| ≤ max M1 0 :=
          le_trans (hM1 ⟨y, hy_mem, rfl⟩) (le_max_left _ _)
        have h3 : (3 : ℝ) ^ (-((N : ℝ) - s)) ≤ (1 + ‖y‖) ^ (-((N : ℝ) - s)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        have hcancel : (3 : ℝ) ^ ((N : ℝ) - s) * (3 : ℝ) ^ (-((N : ℝ) - s)) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]
        calc |fracLapHalf s (bubbleU s) y|
            ≤ max M1 0 := hb1
          _ = max M1 0 * (3 : ℝ) ^ ((N : ℝ) - s) * (3 : ℝ) ^ (-((N : ℝ) - s)) := by
              rw [mul_assoc, hcancel, mul_one]
          _ ≤ max M1 0 * (3 : ℝ) ^ ((N : ℝ) - s) * (1 + ‖y‖) ^ (-((N : ℝ) - s)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ K * (1 + ‖y‖) ^ (-((N : ℝ) - s)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
      · have hy2 : 2 ≤ ‖y‖ := le_of_not_ge hy
        have hlarge := fracLapHalfStep_decay_large_norm hN hrpos hr2 hp0 hpN hC0 hC2
          hg_smooth hg0 hg2 hy2
        have hpr : p + r = (N : ℝ) - s := by simp [p]
        rw [hpr] at hlarge
        have h3 : (‖y‖ / 2) ^ (-((N : ℝ) - s)) ≤
            (3 : ℝ) ^ ((N : ℝ) - s) * (1 + ‖y‖) ^ (-((N : ℝ) - s)) := by
          have h1y : 1 + ‖y‖ ≤ 3 * (‖y‖ / 2) := by linarith
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h1y
            (by linarith : -((N : ℝ) - s) ≤ 0)
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)] at hpow
          have hcancel : (3 : ℝ) ^ ((N : ℝ) - s) * (3 : ℝ) ^ (-((N : ℝ) - s)) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]
          calc (‖y‖ / 2) ^ (-((N : ℝ) - s))
              = (3 : ℝ) ^ ((N : ℝ) - s) *
                  ((3 : ℝ) ^ (-((N : ℝ) - s)) * (‖y‖ / 2) ^ (-((N : ℝ) - s))) := by
                rw [← mul_assoc, hcancel, one_mul]
            _ ≤ (3 : ℝ) ^ ((N : ℝ) - s) * (1 + ‖y‖) ^ (-((N : ℝ) - s)) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
        calc |fracLapHalf s (bubbleU s) y|
            ≤ D * (‖y‖ / 2) ^ (-((N : ℝ) - s)) := hlarge
          _ ≤ D * ((3 : ℝ) ^ ((N : ℝ) - s) * (1 + ‖y‖) ^ (-((N : ℝ) - s))) :=
              mul_le_mul_of_nonneg_left h3 hD
          _ = (D * (3 : ℝ) ^ ((N : ℝ) - s)) * (1 + ‖y‖) ^ (-((N : ℝ) - s)) := by ring
          _ ≤ K * (1 + ‖y‖) ^ (-((N : ℝ) - s)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨K, hK, hdec⟩ := hdecay
  have hint_dom : Integrable (fun y : Euc N => K ^ 2 * (1 + ‖y‖) ^ (-(2 * ((N : ℝ) - s)))) :=
    (integrable_one_add_norm (by simp; linarith : (Module.finrank ℝ (Euc N) : ℝ) <
      2 * ((N : ℝ) - s))).const_mul (K ^ 2)
  refine hint_dom.mono' (hcont.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := hdec y
  have h2 : (fracLapHalf s (bubbleU s) y) ^ 2 ≤ (K * (1 + ‖y‖) ^ (-((N : ℝ) - s))) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc (fracLapHalf s (bubbleU s) y) ^ 2
      ≤ (K * (1 + ‖y‖) ^ (-((N : ℝ) - s))) ^ 2 := h2
    _ = K ^ 2 * (1 + ‖y‖) ^ (-(2 * ((N : ℝ) - s))) := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + ‖y‖) ^ _) 2,
          ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring

/-! ### Section 4: Maximum principles and strict positivity of `fracSobolevConst N s` -/

lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hmax : IsLocalMax f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
  have hcont2 : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.1 hf1).2
  have hdiff1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hdiff2 : Differentiable ℝ (deriv f) := hf1.differentiable (by simp)
  have h0 : deriv f 0 = 0 := hmax.deriv_eq_zero
  have hev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv (deriv f) t :=
    hcont2.continuousAt.eventually (lt_mem_nhds hpos)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 ∧ 0 < deriv (deriv f) t := hmax.and hev_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hε2 : 0 < ε / 2 := half_pos hε
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) (ε / 2), f t ≤ f 0 ∧ 0 < deriv (deriv f) t := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hf'_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (ε / 2), 0 < deriv f t := by
    intro t ht
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv f) ht.1
      hdiff2.continuous.continuousOn (fun u _ => (hdiff2 u).differentiableWithinAt)
    have hc_pos : 0 < deriv (deriv f) c := (hmem c ⟨hc.1.le, le_trans hc.2.le ht.2.le⟩).2
    rw [h0, sub_zero, sub_zero] at hslope
    have : 0 < deriv f t / t := hslope ▸ hc_pos
    exact (div_pos_iff_of_pos_right ht.1).1 this
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope f hε2
    hdiff1.continuous.continuousOn (fun u _ => (hdiff1 u).differentiableWithinAt)
  have hle : f (ε / 2) ≤ f 0 := (hmem (ε / 2) ⟨hε2.le, le_refl _⟩).1
  have hslope_le : (f (ε / 2) - f 0) / (ε / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith [hf'_pos t ht, hslope]

lemma negLaplacian_norm_sq {N : ℕ} (x : Euc N) :
    negLaplacian (fun y : Euc N => ‖y‖ ^ 2) x = -2 * (N : ℝ) := by
  unfold negLaplacian
  have hterm : ∀ i : Fin N,
      deriv (fun t : ℝ => deriv (fun τ : ℝ =>
        ‖x + τ • EuclideanSpace.single i 1‖ ^ 2) t) 0 = 2 := by
    intro i
    set e := EuclideanSpace.single i (1 : ℝ)
    have hsq : ∀ τ : ℝ, ‖x + τ • e‖ ^ 2 = ‖x‖ ^ 2 + 2 * (x i) * τ + τ ^ 2 := by
      intro τ
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin N, ‖(x + τ • e) j‖ ^ 2 =
          ‖x j‖ ^ 2 + if j = i then 2 * (x i) * τ + τ ^ 2 else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [e, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
            ↓reduceIte, smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs]
          ring
        · simp only [e, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
            hj, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
      simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    simp_rw [hsq]
    have hd1 : ∀ t : ℝ, deriv (fun τ : ℝ => ‖x‖ ^ 2 + 2 * (x i) * τ + τ ^ 2) t =
        2 * (x i) + 2 * t := by
      intro t
      have h1 : HasDerivAt (fun τ : ℝ => 2 * (x i) * τ) (2 * (x i)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (x i))
      have h2 : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h12 : HasDerivAt (fun τ : ℝ => ‖x‖ ^ 2 + 2 * (x i) * τ + τ ^ 2)
          (2 * (x i) + 2 * t) t := (h1.const_add (‖x‖ ^ 2)).add h2
      exact h12.deriv
    simp_rw [hd1]
    have h3 : HasDerivAt (fun t : ℝ => 2 * (x i) + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * (x i))
    exact h3.deriv
  simp [hterm]
  ring

lemma eq_zero_of_negLaplacian_eq_zero {N : ℕ} (hN : 1 ≤ N) {h : Euc N → ℝ}
    (hh : ContDiff ℝ 2 h) (hvan : ∀ ε > 0, ∃ R : ℝ, ∀ y : Euc N, R ≤ ‖y‖ → |h y| ≤ ε)
    (hlap : ∀ x : Euc N, negLaplacian h x = 0) : ∀ x : Euc N, h x = 0 := by
  have hle : ∀ (u : Euc N → ℝ), ContDiff ℝ 2 u →
      (∀ ε > 0, ∃ R : ℝ, ∀ y : Euc N, R ≤ ‖y‖ → |u y| ≤ ε) →
      (∀ x : Euc N, negLaplacian u x = 0) →
      ∀ (x : Euc N) (η : ℝ), 0 < η → u x ≤ η := by
    intro u hu huvan hulap x η hη
    obtain ⟨R0, hR0⟩ := huvan (η / 2) (half_pos hη)
    set R := max (max R0 1) (‖x‖ + 1)
    have hR1 : 1 ≤ R := le_trans (le_max_right R0 1) (le_max_left _ _)
    have hR0_le : R0 ≤ R := le_trans (le_max_left R0 1) (le_max_left _ _)
    have hxR : ‖x‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hRpos : 0 < R := by linarith
    set c := η / (2 * R ^ 2)
    have hcpos : 0 < c := by positivity
    set ψ : Euc N → ℝ := fun y => u y + c * ‖y‖ ^ 2
    have hψ_cd : ContDiff ℝ 2 ψ :=
      hu.add (contDiff_const.mul (contDiff_of_top_nat (contDiff_norm_sq ℝ) 2))
    have hne : (Metric.closedBall (0 : Euc N) R).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hRpos.le⟩
    obtain ⟨y0, hy0_mem, hy0_max⟩ :=
      (isCompact_closedBall (0 : Euc N) R).exists_isMaxOn hne hψ_cd.continuous.continuousOn
    have hy0_norm_le : ‖y0‖ ≤ R := by simpa [Metric.mem_closedBall] using hy0_mem
    have hy0_eq : ‖y0‖ = R := by
      by_contra hne_R
      have hy0_lt : ‖y0‖ < R := lt_of_le_of_ne hy0_norm_le hne_R
      have hy0_ball : y0 ∈ Metric.ball (0 : Euc N) R := by simpa [Metric.mem_ball] using hy0_lt
      have hloc : IsLocalMax ψ y0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy0_ball] with y hy
        exact hy0_max (Metric.ball_subset_closedBall hy)
      have hlap_nonneg : 0 ≤ negLaplacian ψ y0 := by
        unfold negLaplacian
        rw [neg_nonneg]
        refine Finset.sum_nonpos fun i _ => ?_
        have hline_cd : ContDiff ℝ 2 (fun τ : ℝ => ψ (y0 + τ • EuclideanSpace.single i 1)) :=
          hψ_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
        have hline_max : IsLocalMax (fun τ : ℝ => ψ (y0 + τ • EuclideanSpace.single i 1)) 0 := by
          have hcont_line :
              ContinuousAt (fun τ : ℝ => y0 + τ • EuclideanSpace.single i (1 : ℝ)) 0 :=
            (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
          have h0 : (fun τ : ℝ => y0 + τ • EuclideanSpace.single i (1 : ℝ)) 0 = y0 := by simp
          change ∀ᶠ τ in 𝓝 (0 : ℝ),
            ψ (y0 + τ • EuclideanSpace.single i (1 : ℝ)) ≤
              ψ (y0 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))
          rw [show y0 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = y0 from h0]
          exact hcont_line.eventually (by rw [h0]; exact hloc)
        exact deriv_deriv_nonpos_of_isLocalMax hline_cd hline_max
      have hlap_val : negLaplacian ψ y0 = -2 * (N : ℝ) * c := by
        simp only [ψ]
        rw [negLaplacian_add hu
          (contDiff_const.mul (contDiff_of_top_nat (contDiff_norm_sq ℝ) 2)) y0,
          hulap y0, zero_add,
          negLaplacian_const_mul c (contDiff_of_top_nat (contDiff_norm_sq ℝ) 2) y0,
          negLaplacian_norm_sq y0]
        ring
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hx_mem : x ∈ Metric.closedBall (0 : Euc N) R := by
      simpa [Metric.mem_closedBall] using hxR.le
    have hψx_le : ψ x ≤ ψ y0 := hy0_max hx_mem
    have hux_le : u x ≤ ψ x := by
      simp only [ψ]
      linarith [mul_nonneg hcpos.le (sq_nonneg ‖x‖)]
    have huy0 : u y0 ≤ η / 2 := (abs_le.1 (hR0 y0 (by linarith))).2
    have hcy0 : c * ‖y0‖ ^ 2 = η / 2 := by
      rw [hy0_eq]; simp only [c]; field_simp [hRpos.ne']
    linarith [show ψ y0 = u y0 + c * ‖y0‖ ^ 2 from rfl]
  intro x
  have h1 : h x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := hle h hh hvan hlap x (h x / 2) (half_pos hpos)
    linarith
  have h2 : -h x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hneg_cd : ContDiff ℝ 2 (fun y => (-1 : ℝ) * h y) := contDiff_const.mul hh
    have hneg_van : ∀ ε > 0, ∃ R : ℝ, ∀ y : Euc N, R ≤ ‖y‖ → |(-1 : ℝ) * h y| ≤ ε := by
      intro ε hε; obtain ⟨R, hR⟩ := hvan ε hε
      exact ⟨R, fun y hy => by simpa using hR y hy⟩
    have hneg_lap : ∀ y : Euc N, negLaplacian (fun z => (-1 : ℝ) * h z) y = 0 := fun y => by
      rw [negLaplacian_const_mul (-1) hh y, hlap y, mul_zero]
    have := hle (fun y => (-1 : ℝ) * h y) hneg_cd hneg_van hneg_lap x ((-h x) / 2) (half_pos hpos)
    linarith
  linarith

lemma eq_zero_of_fracLapHalfStep_eq_zero {N : ℕ} (hN : 1 ≤ N) {r M0 M2 : ℝ}
    (hr0 : 0 < r) (hr2 : r < 2) {g : Euc N → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : ∀ y, |g y| ≤ M0) (hg2 : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M2)
    (hvan : ∀ ε > 0, ∃ R : ℝ, ∀ y : Euc N, R ≤ ‖y‖ → |g y| ≤ ε)
    (hzero : ∀ x : Euc N, fracLapHalfStep r g x = 0) : ∀ x : Euc N, g x = 0 := by
  have hnonpos : ∀ (u : Euc N → ℝ), ContDiff ℝ 2 u →
      (∀ y, |u y| ≤ M0) → (∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M2) →
      (∀ ε > 0, ∃ R : ℝ, ∀ y : Euc N, R ≤ ‖y‖ → |u y| ≤ ε) →
      (∀ x : Euc N, fracLapHalfStep r u x = 0) →
      ∀ x : Euc N, u x ≤ 0 := by
    intro u hu hu0 hu2 huvan huzero x1
    by_contra hpos
    push Not at hpos
    obtain ⟨R0, hR0⟩ := huvan (u x1 / 2) (half_pos hpos)
    set R := max (max R0 1) (‖x1‖ + 1)
    have hR0_le : R0 ≤ R := le_trans (le_max_left R0 1) (le_max_left _ _)
    have hR1 : 1 ≤ R := le_trans (le_max_right R0 1) (le_max_left _ _)
    have hx1R : ‖x1‖ ≤ R := le_trans (by linarith) (le_max_right _ _)
    have hne : (Metric.closedBall (0 : Euc N) R).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by linarith)⟩
    obtain ⟨x0, hx0_mem, hx0_max⟩ :=
      (isCompact_closedBall (0 : Euc N) R).exists_isMaxOn hne hu.continuous.continuousOn
    have hx0_norm : ‖x0‖ ≤ R := by simpa [Metric.mem_closedBall] using hx0_mem
    have hM_ge : u x1 ≤ u x0 := hx0_max (by simpa [Metric.mem_closedBall] using hx1R)
    have hM_pos : 0 < u x0 := lt_of_lt_of_le hpos hM_ge
    have hglob_max : ∀ y : Euc N, u y ≤ u x0 := by
      intro y
      by_cases hy : ‖y‖ ≤ R
      · exact hx0_max (by simpa [Metric.mem_closedBall] using hy)
      · have hyR : R ≤ ‖y‖ := le_of_not_ge hy
        have := (abs_le.1 (hR0 y (le_trans hR0_le hyR))).2
        linarith
    set F : Euc N → ℝ := fun z =>
      (u (x0 + z) + u (x0 - z) - 2 * u x0) / ‖z‖ ^ ((N : ℝ) + r)
    have hF_int : Integrable F := integrable_second_diff_div_norm hN hr0 hr2 hu hu0 hu2 x0
    have hF_nonpos : ∀ z : Euc N, F z ≤ 0 := fun z =>
      div_nonpos_of_nonpos_of_nonneg (by linarith [hglob_max (x0 + z), hglob_max (x0 - z)])
        (Real.rpow_nonneg (norm_nonneg z) _)
    set z0 : Euc N := (2 * R + 2) • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
    have hz0_norm : ‖z0‖ = 2 * R + 2 := by
      simp [z0, norm_smul, PiLp.norm_single, abs_of_pos (by linarith : 0 < 2 * R + 2)]
    set c : ℝ := u x0 / (2 * R + 3) ^ ((N : ℝ) + r)
    have hc_pos : 0 < c := div_pos hM_pos (Real.rpow_pos_of_pos (by linarith) _)
    have hF_ball : ∀ z ∈ Metric.ball z0 1, F z ≤ -c := by
      intro z hz
      have hdz : ‖z - z0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hz_le : ‖z‖ ≤ 2 * R + 3 := by
        have := norm_add_le (z - z0) z0
        rw [sub_add_cancel, hz0_norm] at this
        linarith
      have hz_ge : 2 * R + 1 ≤ ‖z‖ := by
        have := norm_add_le z (z0 - z)
        rw [add_sub_cancel, norm_sub_rev, hz0_norm] at this
        linarith
      have hplus : R ≤ ‖x0 + z‖ := by
        have := norm_add_le (x0 + z) (-x0)
        rw [add_neg_cancel_comm, norm_neg] at this
        linarith
      have hminus : R ≤ ‖x0 - z‖ := by
        have := norm_add_le (z - x0) x0
        rw [sub_add_cancel, norm_sub_rev] at this
        linarith
      have hu_plus : u (x0 + z) ≤ u x0 / 2 := by
        have := (abs_le.1 (hR0 (x0 + z) (le_trans hR0_le hplus))).2
        linarith
      have hu_minus : u (x0 - z) ≤ u x0 / 2 := by
        have := (abs_le.1 (hR0 (x0 - z) (le_trans hR0_le hminus))).2
        linarith
      have hnum : u (x0 + z) + u (x0 - z) - 2 * u x0 ≤ -u x0 := by linarith
      have hden_pos : 0 < ‖z‖ ^ ((N : ℝ) + r) :=
        Real.rpow_pos_of_pos (by linarith) _
      have hden_le : ‖z‖ ^ ((N : ℝ) + r) ≤ (2 * R + 3) ^ ((N : ℝ) + r) :=
        Real.rpow_le_rpow (norm_nonneg z) hz_le (by positivity)
      calc F z = (u (x0 + z) + u (x0 - z) - 2 * u x0) / ‖z‖ ^ ((N : ℝ) + r) := rfl
        _ ≤ (-u x0) / ‖z‖ ^ ((N : ℝ) + r) := div_le_div_of_nonneg_right hnum hden_pos.le
        _ = -(u x0 / ‖z‖ ^ ((N : ℝ) + r)) := neg_div _ _
        _ ≤ -(u x0 / (2 * R + 3) ^ ((N : ℝ) + r)) := by
            rw [neg_le_neg_iff]
            exact div_le_div_of_nonneg_left hM_pos.le hden_pos hden_le
        _ = -c := rfl
    have hint_neg : ∫ z, F z < 0 := by
      have h1 : ∫ z, F z ≤ ∫ z in Metric.ball z0 1, F z := by
        have := setIntegral_le_integral (s := Metric.ball z0 1) hF_int.neg
          (Eventually.of_forall fun z => neg_nonneg.2 (hF_nonpos z))
        simp only [Pi.neg_apply] at this
        rw [integral_neg, integral_neg, neg_le_neg_iff] at this
        exact this
      have h2 : ∫ z in Metric.ball z0 1, F z ≤
          ∫ _z in Metric.ball z0 1, (-c) :=
        setIntegral_mono_on hF_int.integrableOn
          (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball hF_ball
      have hvol_pos : 0 < volume.real (Metric.ball z0 1) :=
        ENNReal.toReal_pos
          (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 zero_lt_one)).ne'
          measure_ball_lt_top.ne
      rw [setIntegral_const, smul_eq_mul] at h2
      nlinarith
    have hstep0 := huzero x0
    unfold fracLapHalfStep at hstep0
    rw [if_neg hr0.ne'] at hstep0
    have hc_const : 0 < fracConst N (r / 2) / 2 :=
      div_pos (fracConst_pos (by linarith) (by linarith)) zero_lt_two
    have hgt : 0 < -(fracConst N (r / 2) / 2) * ∫ z, F z := by nlinarith
    change -(fracConst N (r / 2) / 2) * ∫ z, F z = 0 at hstep0
    linarith
  intro x
  have h1 := hnonpos g hg hg0 hg2 hvan hzero x
  have h2 : (-1 : ℝ) * g x ≤ 0 := by
    refine hnonpos (fun y => (-1 : ℝ) * g y) (contDiff_const.mul hg)
      (fun y => by simpa using hg0 y)
      (fun y => ?_)
      (fun ε hε => by
        obtain ⟨R, hR⟩ := hvan ε hε
        exact ⟨R, fun y hy => by simpa using hR y hy⟩)
      (fun y => by rw [fracLapHalfStep_const_mul (-1) g y, hzero y, mul_zero]) x
    rw [norm_fderiv_fderiv_const_mul (-1 : ℝ) hg y, abs_neg, abs_one, one_mul]
    exact hg2 y
  linarith

lemma exists_nonzero_fracLapHalf_bubbleU {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs0 : 0 < s) (hsN : s < (N : ℝ) / 2) :
    ∃ x : Euc N, fracLapHalf s (bubbleU s) x ≠ 0 := by
  by_contra hall
  push Not at hall
  set m := ⌊s / 2⌋₊
  set r := s - 2 * (m : ℝ)
  set p := (N : ℝ) - s - r
  have ⟨hr0, hr2⟩ := floor_half_rem hs0
  have hrm : r ≤ s := by
    have : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
    linarith
  have hp0 : 0 < p := by simp only [p]; linarith
  have hvan_of_decay : ∀ (f : Euc N → ℝ) (C q : ℝ), 0 ≤ C → 0 < q →
      (∀ y, |f y| ≤ C * (1 + ‖y‖) ^ (-q)) →
      ∀ ε > 0, ∃ R : ℝ, ∀ y : Euc N, R ≤ ‖y‖ → |f y| ≤ ε := by
    intro f C q hC hq hf ε hε
    refine ⟨((C + 1) / ε) ^ (1 / q), fun y hy => ?_⟩
    have hbase_pos : 0 < (C + 1) / ε := by positivity
    have h1y : ((C + 1) / ε) ^ (1 / q) ≤ 1 + ‖y‖ := by linarith
    have hpow : (1 + ‖y‖) ^ (-q) ≤ (((C + 1) / ε) ^ (1 / q)) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hbase_pos _) h1y (by linarith)
    have hmulq : (1 / q) * (-q) = -1 := by field_simp [hq.ne']
    rw [← Real.rpow_mul hbase_pos.le, hmulq, Real.rpow_neg_one, inv_div] at hpow
    calc |f y| ≤ C * (1 + ‖y‖) ^ (-q) := hf y
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hpow hC
      _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  -- First show `negLaplacian^[m] (bubbleU s) = 0`
  have hgm_zero : ∀ x : Euc N, negLaplacian^[m] (bubbleU s) x = 0 := by
    by_cases hr : r = 0
    · intro x
      have hx := hall x
      unfold fracLapHalf fracLapHalfStep at hx
      simpa [m, r, hr] using hx
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      obtain ⟨C0, C2, hC0, hC2, hg0, hg2⟩ := bubble_iterated_decay (N := N) hs0 hsN
      have hg_cd : ContDiff ℝ 2 (negLaplacian^[m] (bubbleU (N := N) s)) :=
        contDiff_negLaplacian_iterate_nat m 2 (contDiff_of_top_nat (contDiff_bubbleU s) _)
      have hg0_unif : ∀ y : Euc N, |negLaplacian^[m] (bubbleU s) y| ≤ C0 := fun y => by
        have h1 : (1 + ‖y‖) ^ (-p) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (neg_nonpos.2 hp0.le)
        exact le_trans (hg0 y) (by nlinarith)
      have hg2_unif : ∀ y : Euc N,
          ‖fderiv ℝ (fderiv ℝ (negLaplacian^[m] (bubbleU s))) y‖ ≤ C2 := fun y => by
        have h1 : (1 + ‖y‖) ^ (-(p + 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
            (neg_nonpos.2 (by linarith))
        exact le_trans (hg2 y) (by nlinarith)
      exact eq_zero_of_fracLapHalfStep_eq_zero hN hrpos hr2 hg_cd hg0_unif hg2_unif
        (hvan_of_decay _ C0 p hC0 hp0 hg0) hall
  -- Now descend by induction on `k ≤ m` to show `bubbleU s = 0`
  set α : ℝ := ((N : ℝ) - 2 * s) / 2
  have hα : 0 < α := by simp only [α]; linarith
  have hdesc : ∀ k : ℕ, (∀ x : Euc N, negLaplacian^[k] (bubbleU s) x = 0) →
      ∀ x : Euc N, bubbleU (N := N) s x = 0 := by
    intro k
    induction k with
    | zero => intro h0; exact h0
    | succ k ih =>
      intro hk1
      refine ih (eq_zero_of_negLaplacian_eq_zero hN
        (contDiff_negLaplacian_iterate_nat k 2 (contDiff_of_top_nat (contDiff_bubbleU s) _)) ?_ ?_)
      · obtain ⟨c, hc⟩ := negLaplacian_iterate_bubble_repr (N := N) k α
        have hdec : ∀ y : Euc N,
            |negLaplacian^[k] (bubbleU s) y| ≤
              (∑ j : Fin (k + 1), |c j|) * (1 + ‖y‖ ^ 2) ^ (-(α + (k : ℝ))) := by
          intro y
          rw [show bubbleU (N := N) s = fun z => (1 + ‖z‖ ^ 2) ^ (-α) from rfl, hc y,
            Finset.sum_mul]
          calc |∑ j : Fin (k + 1), c j * (1 + ‖y‖ ^ 2) ^ (-(α + (k : ℝ) + (j : ℝ)))|
              ≤ ∑ j : Fin (k + 1), |c j * (1 + ‖y‖ ^ 2) ^ (-(α + (k : ℝ) + (j : ℝ)))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin (k + 1), |c j| * (1 + ‖y‖ ^ 2) ^ (-(α + (k : ℝ))) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖y‖])
                  (by linarith [Nat.cast_nonneg (α := ℝ) j.1])
        have hdec2 : ∀ y : Euc N,
            |negLaplacian^[k] (bubbleU s) y| ≤
              ((∑ j : Fin (k + 1), |c j|) * (2 : ℝ) ^ (α + (k : ℝ))) *
                (1 + ‖y‖) ^ (-(2 * (α + (k : ℝ)))) := by
          intro y
          have hjb := rpow_neg_one_add_norm_sq_le (r := 2 * (α + (k : ℝ))) y (by positivity)
          have heq1 : -(2 * (α + (k : ℝ))) / 2 = -(α + (k : ℝ)) := by ring
          have heq2 : 2 * (α + (k : ℝ)) / 2 = α + (k : ℝ) := by ring
          rw [heq1, heq2] at hjb
          calc |negLaplacian^[k] (bubbleU s) y|
              ≤ (∑ j : Fin (k + 1), |c j|) * (1 + ‖y‖ ^ 2) ^ (-(α + (k : ℝ))) := hdec y
            _ ≤ (∑ j : Fin (k + 1), |c j|) *
                  ((2 : ℝ) ^ (α + (k : ℝ)) * (1 + ‖y‖) ^ (-(2 * (α + (k : ℝ))))) :=
                mul_le_mul_of_nonneg_left hjb (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            _ = _ := by ring
        exact hvan_of_decay _ _ (2 * (α + (k : ℝ)))
          (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
          (by positivity) hdec2
      · intro x
        have := hk1 x
        rwa [Function.iterate_succ_apply'] at this
  have hU0 := hdesc m hgm_zero 0
  simp [bubbleU] at hU0

lemma pos_integral_of_continuous_nonneg_exists_pos {N : ℕ} {f : Euc N → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f)
    (hf_nn : ∀ x, 0 ≤ f x) {x0 : Euc N} (hx0 : 0 < f x0) :
    0 < ∫ x, f x := by
  have hev : ∀ᶠ x in 𝓝 x0, f x0 / 2 < f x :=
    hf_cont.continuousAt.eventually (lt_mem_nhds (half_lt_self hx0))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h1 : ∫ _x in Metric.ball x0 ρ, (f x0 / 2) ≤ ∫ x in Metric.ball x0 ρ, f x :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hf_int.integrableOn measurableSet_ball (fun x hx => (hball hx).le)
  have h2 : ∫ x in Metric.ball x0 ρ, f x ≤ ∫ x, f x :=
    setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
  rw [setIntegral_const, smul_eq_mul] at h1
  have hvol : 0 < volume.real (Metric.ball x0 ρ) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hρ)).ne'
      measure_ball_lt_top.ne
  have hprod : 0 < volume.real (Metric.ball x0 ρ) * (f x0 / 2) :=
    mul_pos hvol (half_pos hx0)
  linarith

lemma pos_integral_sq_fracLapHalf_bubbleU {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs0 : 0 < s) (hsN : s < (N : ℝ) / 2) :
    0 < ∫ y : Euc N, (fracLapHalf s (bubbleU s) y) ^ 2 := by
  obtain ⟨hint, hcont⟩ := integrable_sq_fracLapHalf_bubbleU hN hs0 hsN
  obtain ⟨x0, hx0⟩ := exists_nonzero_fracLapHalf_bubbleU hN hs0 hsN
  exact pos_integral_of_continuous_nonneg_exists_pos (hcont.pow 2) hint
    (fun y => sq_nonneg _) (sq_pos_of_ne_zero hx0)

lemma integrable_critExp_bubbleU {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hsN : s < (N : ℝ) / 2) :
    Integrable (fun y : Euc N => |bubbleU s y| ^ critExp N s) ∧
      0 < critNorm s (bubbleU (N := N) s) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsub : 0 < (N : ℝ) - 2 * s := by linarith
  have hpeq : ∀ y : Euc N, |bubbleU s y| ^ critExp N s = (1 + ‖y‖ ^ 2) ^ (-(2 * (N : ℝ)) / 2) := by
    intro y
    unfold bubbleU critExp
    rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
      ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp [hsub.ne']
  have hint : Integrable (fun y : Euc N => |bubbleU s y| ^ critExp N s) := by
    simp_rw [hpeq]
    refine integrable_rpow_neg_one_add_norm_sq ?_
    simp; linarith
  refine ⟨hint, ?_⟩
  unfold critNorm
  refine Real.rpow_pos_of_pos ?_ _
  have hcont : Continuous (fun y : Euc N => |bubbleU s y| ^ critExp N s) := by
    simp_rw [hpeq]
    exact (contDiff_rpow_add_norm_sq zero_lt_one _).continuous
  refine pos_integral_of_continuous_nonneg_exists_pos hcont hint
    (fun y => Real.rpow_nonneg (abs_nonneg _) _) (x0 := 0) ?_
  simp [bubbleU]

lemma fracSobolevConst_pos {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs0 : 0 < s) (hsN : s < (N : ℝ) / 2) :
    0 < fracSobolevConst N s := by
  unfold fracSobolevConst
  exact div_pos (pos_integral_sq_fracLapHalf_bubbleU hN hs0 hsN)
    (pow_pos (integrable_critExp_bubbleU hN hsN).2 2)

/-! ### Section 5: Part 1 — Asymptotics of `critNorm`, `fracEnergy`, and `fracBarycenter` -/

lemma integral_comp_affine_pos {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc N → F) (c : Euc N) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Euc N, f x = ε ^ N • ∫ y : Euc N, f (c + ε • y) := by
  have h1 := integral_add_left_eq_self (μ := (volume : Measure (Euc N))) f c
  have h2 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euc N))
    (fun z => f (c + z)) ε (hR := hε.le)
  have hfin : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
  rw [hfin] at h2
  rw [← h1, h2, smul_smul, mul_inv_cancel₀ (pow_ne_zero N hε.ne'), one_smul]

lemma tendsto_critNorm_cutoff {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hsN : s < (N : ℝ) / 2) {σ : Euc N} {φ : Euc N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_cont : Continuous φ) (hφ_bdd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφ_one : ∀ x ∈ Metric.ball σ δ, φ x = 1) :
    Tendsto (fun t => critNorm s (fun x => φ x * struweU s σ t x))
      (nhdsWithin 1 (Iio 1)) (nhds (critNorm s (bubbleU (N := N) s))) := by
  set p := critExp N s
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsub : 0 < (N : ℝ) - 2 * s := by linarith
  have hp_pos : 0 < p := div_pos (by positivity) hsub
  obtain ⟨hU_int, hU_pos⟩ := integrable_critExp_bubbleU hN hsN
  have hInt_eq : ∀ t : ℝ, t < 1 →
      (∫ x : Euc N, |φ x * struweU s σ t x| ^ p) =
        ∫ y : Euc N, |φ (t • σ + (1 - t) • y)| ^ p * |bubbleU s y| ^ p := by
    intro t ht
    have hε : 0 < 1 - t := by linarith
    rw [integral_comp_affine_pos _ (t • σ) hε, smul_eq_mul, ← integral_const_mul]
    congr 1; ext y
    rw [struweU_eq_scaled_bubbleU ht σ (t • σ + (1 - t) • y)]
    have hy : (1 - t)⁻¹ • (t • σ + (1 - t) • y - t • σ) = y := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    rw [hy, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _),
      Real.mul_rpow (abs_nonneg _) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hε.le _) (abs_nonneg _),
      ← Real.rpow_mul hε.le]
    have hexp : -(((N : ℝ) - 2 * s) / 2) * p = -(N : ℝ) := by
      simp only [p, critExp]; field_simp [hsub.ne']
    rw [hexp, ← Real.rpow_natCast (1 - t) N]
    have hcancel : (1 - t) ^ (N : ℝ) * (1 - t) ^ (-(N : ℝ)) = 1 := by
      rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    calc (1 - t) ^ (N : ℝ) *
          (|φ (t • σ + (1 - t) • y)| ^ p * ((1 - t) ^ (-(N : ℝ)) * |bubbleU s y| ^ p))
        = ((1 - t) ^ (N : ℝ) * (1 - t) ^ (-(N : ℝ))) *
            (|φ (t • σ + (1 - t) • y)| ^ p * |bubbleU s y| ^ p) := by ring
      _ = |φ (t • σ + (1 - t) • y)| ^ p * |bubbleU s y| ^ p := by rw [hcancel, one_mul]
  have htend_int : Tendsto (fun t => ∫ x : Euc N, |φ x * struweU s σ t x| ^ p)
      (nhdsWithin 1 (Iio 1)) (nhds (∫ y : Euc N, |bubbleU s y| ^ p)) := by
    have hev : (fun t => ∫ x : Euc N, |φ x * struweU s σ t x| ^ p) =ᶠ[nhdsWithin 1 (Iio 1)]
        fun t => ∫ y : Euc N, |φ (t • σ + (1 - t) • y)| ^ p * |bubbleU s y| ^ p :=
      Eventually.mono self_mem_nhdsWithin fun t ht => hInt_eq t ht
    rw [tendsto_congr' hev]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => |bubbleU s y| ^ p) ?_ ?_ hU_int ?_
    · refine Eventually.of_forall fun t => ?_
      have haff : Continuous (fun y : Euc N => t • σ + (1 - t) • y) :=
        (continuous_id.const_smul (1 - t)).const_add (t • σ)
      have hc1 : Continuous (fun y : Euc N => |φ (t • σ + (1 - t) • y)| ^ p) :=
        ((hφ_cont.comp haff).abs).rpow_const (fun _ => Or.inr hp_pos.le)
      have hc2 : Continuous (fun y : Euc N => |bubbleU (N := N) s y| ^ p) :=
        ((contDiff_bubbleU s).continuous.abs).rpow_const (fun _ => Or.inr hp_pos.le)
      exact (hc1.mul hc2).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
      have hφ1 : |φ (t • σ + (1 - t) • y)| ^ p ≤ 1 := by
        rw [abs_of_nonneg (hφ_bdd _).1]
        exact Real.rpow_le_one (hφ_bdd _).1 (hφ_bdd _).2 hp_pos.le
      nlinarith [Real.rpow_nonneg (abs_nonneg (bubbleU s y)) p]
    · refine Eventually.of_forall fun y => ?_
      have hpt : Tendsto (fun t : ℝ => t • σ + (1 - t) • y) (nhdsWithin 1 (Iio 1)) (nhds σ) := by
        have hc : Continuous (fun t : ℝ => t • σ + (1 - t) • y) :=
          (continuous_id.smul continuous_const).add
            ((continuous_const.sub continuous_id).smul continuous_const)
        have h1 : Tendsto (fun t : ℝ => t • σ + (1 - t) • y) (nhds 1)
            (nhds ((1 : ℝ) • σ + (1 - 1 : ℝ) • y)) := hc.continuousAt.tendsto
        simpa using h1.mono_left nhdsWithin_le_nhds
      have hev_one : (fun t : ℝ => |φ (t • σ + (1 - t) • y)| ^ p * |bubbleU s y| ^ p) =ᶠ[
          nhdsWithin 1 (Iio 1)] fun _ => |bubbleU s y| ^ p := by
        filter_upwards [hpt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))] with t ht
        rw [hφ_one _ ht, abs_one, Real.one_rpow, one_mul]
      exact tendsto_const_nhds.congr' hev_one.symm
  have hIpos : 0 < ∫ y : Euc N, |bubbleU s y| ^ p := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ ∫ y : Euc N, |bubbleU s y| ^ p :=
      integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
    have h0 : ∫ y : Euc N, |bubbleU s y| ^ p = 0 := le_antisymm hle hnn
    unfold critNorm at hU_pos
    rw [h0, Real.zero_rpow (by positivity)] at hU_pos
    exact lt_irrefl 0 hU_pos
  unfold critNorm
  exact htend_int.rpow_const (Or.inl hIpos.ne')

lemma tendsto_energy_and_barycenter_struweU {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs0 : 0 < s) (hsN : s < (N : ℝ) / 2)
    {Ω : Set (Euc N)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {σ : Euc N} (hσΩ : σ ∈ Ω) :
    Tendsto (fun t => fracEnergy s Ω (struweU s σ t))
      (nhdsWithin 1 (Iio 1)) (nhds (∫ y : Euc N, (fracLapHalf s (bubbleU s) y) ^ 2)) ∧
    Tendsto (fun t => fracBarycenter s Ω (struweU s σ t))
      (nhdsWithin 1 (Iio 1))
      (nhds ((∫ y : Euc N, (fracLapHalf s (bubbleU s) y) ^ 2) • σ)) := by
  classical
  obtain ⟨hU_int, hU_cont⟩ := integrable_sq_fracLapHalf_bubbleU hN hs0 hsN
  obtain ⟨MΩ, hMΩ⟩ := hΩ_bdd.subset_closedBall (0 : Euc N)
  set M := max MΩ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_le : ∀ x ∈ Ω, ‖x‖ ≤ M := fun x hx =>
    le_trans (by simpa [Metric.mem_closedBall] using hMΩ hx) (le_max_left _ _)
  have hE_eq : ∀ t : ℝ, t < 1 →
      fracEnergy s Ω (struweU s σ t) =
        ∫ y : Euc N, Ω.indicator (fun _ => (1 : ℝ)) (t • σ + (1 - t) • y) *
          (fracLapHalf s (bubbleU s) y) ^ 2 := by
    intro t ht
    have hε : 0 < 1 - t := by linarith
    unfold fracEnergy
    rw [← integral_indicator hΩ_open.measurableSet,
      integral_comp_affine_pos _ (t • σ) hε, smul_eq_mul, ← integral_const_mul]
    congr 1; ext y
    by_cases hmem : t • σ + (1 - t) • y ∈ Ω
    · simp only [Set.indicator_of_mem hmem, one_mul, fracLapHalf_struweU ht σ]
      have hy : (1 - t)⁻¹ • (t • σ + (1 - t) • y - t • σ) = y := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      rw [hy, mul_pow, ← Real.rpow_natCast ((1 - t) ^ _) 2, ← Real.rpow_mul hε.le,
        ← mul_assoc, ← Real.rpow_natCast (1 - t) N, ← Real.rpow_add hε]
      have hexp : (N : ℝ) + -(N : ℝ) / 2 * (2 : ℕ) = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero, one_mul]
    · simp [Set.indicator_of_notMem hmem]
  have hB_eq : ∀ t : ℝ, t < 1 →
      fracBarycenter s Ω (struweU s σ t) =
        ∫ y : Euc N,
          if t • σ + (1 - t) • y ∈ Ω then
            (fracLapHalf s (bubbleU s) y) ^ 2 • (t • σ + (1 - t) • y)
          else 0 := by
    intro t ht
    have hε : 0 < 1 - t := by linarith
    unfold fracBarycenter
    rw [← integral_indicator hΩ_open.measurableSet,
      integral_comp_affine_pos _ (t • σ) hε, ← integral_smul]
    congr 1; ext y
    by_cases hmem : t • σ + (1 - t) • y ∈ Ω
    · simp only [Set.indicator_of_mem hmem, if_pos hmem, fracLapHalf_struweU ht σ]
      have hy : (1 - t)⁻¹ • (t • σ + (1 - t) • y - t • σ) = y := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      rw [hy, mul_pow, ← Real.rpow_natCast ((1 - t) ^ _) 2, ← Real.rpow_mul hε.le,
        smul_smul, ← mul_assoc, ← Real.rpow_natCast (1 - t) N, ← Real.rpow_add hε]
      have hexp : (N : ℝ) + -(N : ℝ) / 2 * (2 : ℕ) = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero, one_mul]
    · simp [Set.indicator_of_notMem hmem, if_neg hmem]
  have hpt : ∀ y : Euc N,
      Tendsto (fun t : ℝ => t • σ + (1 - t) • y) (nhdsWithin (1 : ℝ) (Iio 1)) (nhds σ) := by
    intro y
    have hc : Continuous (fun t : ℝ => t • σ + (1 - t) • y) :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have h1 : Tendsto (fun t : ℝ => t • σ + (1 - t) • y) (nhds 1)
        (nhds ((1 : ℝ) • σ + (1 - 1 : ℝ) • y)) := hc.continuousAt.tendsto
    simpa using h1.mono_left nhdsWithin_le_nhds
  constructor
  · have hev : (fun t => fracEnergy s Ω (struweU s σ t)) =ᶠ[nhdsWithin (1 : ℝ) (Iio 1)]
        fun t => ∫ y : Euc N, Ω.indicator (fun _ => (1 : ℝ)) (t • σ + (1 - t) • y) *
          (fracLapHalf s (bubbleU s) y) ^ 2 :=
      Eventually.mono self_mem_nhdsWithin fun t ht => hE_eq t ht
    rw [tendsto_congr' hev]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => (fracLapHalf s (bubbleU s) y) ^ 2) ?_ ?_ hU_int ?_
    · refine Eventually.of_forall fun t => ?_
      have haff : Continuous (fun y : Euc N => t • σ + (1 - t) • y) :=
        (continuous_id.const_smul (1 - t)).const_add (t • σ)
      have hm1 :
          Measurable (fun y : Euc N => Ω.indicator (fun _ => (1 : ℝ)) (t • σ + (1 - t) • y)) :=
        (measurable_const.indicator hΩ_open.measurableSet).comp haff.measurable
      exact (hm1.mul (hU_cont.pow 2).measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
      by_cases hmem : t • σ + (1 - t) • y ∈ Ω
      · simp [Set.indicator_of_mem hmem, Real.norm_of_nonneg (sq_nonneg _)]
      · simp [Set.indicator_of_notMem hmem, sq_nonneg]
    · refine Eventually.of_forall fun y => ?_
      have hev1 : (fun t : ℝ => Ω.indicator (fun _ => (1 : ℝ)) (t • σ + (1 - t) • y) *
          (fracLapHalf s (bubbleU s) y) ^ 2) =ᶠ[nhdsWithin (1 : ℝ) (Iio 1)]
          fun _ => (fracLapHalf s (bubbleU s) y) ^ 2 := by
        filter_upwards [hpt y (hΩ_open.mem_nhds hσΩ)] with t ht
        have ht' : t • σ + (1 - t) • y ∈ Ω := ht
        simp [Set.indicator_of_mem ht']
      exact tendsto_const_nhds.congr' hev1.symm
  · have hev : (fun t => fracBarycenter s Ω (struweU s σ t)) =ᶠ[nhdsWithin (1 : ℝ) (Iio 1)]
        fun t => ∫ y : Euc N,
          if t • σ + (1 - t) • y ∈ Ω then
            (fracLapHalf s (bubbleU s) y) ^ 2 • (t • σ + (1 - t) • y)
          else 0 :=
      Eventually.mono self_mem_nhdsWithin fun t ht => hB_eq t ht
    rw [tendsto_congr' hev, ← integral_smul_const]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => M * (fracLapHalf s (bubbleU s) y) ^ 2) ?_ ?_ (hU_int.const_mul M) ?_
    · refine Eventually.of_forall fun t => ?_
      have haff : Continuous (fun y : Euc N => t • σ + (1 - t) • y) :=
        (continuous_id.const_smul (1 - t)).const_add (t • σ)
      have hm_set : MeasurableSet {y : Euc N | t • σ + (1 - t) • y ∈ Ω} :=
        hΩ_open.measurableSet.preimage haff.measurable
      have hm_fun : Measurable (fun y : Euc N =>
          (fracLapHalf s (bubbleU s) y) ^ 2 • (t • σ + (1 - t) • y)) :=
        (hU_cont.pow 2).measurable.smul haff.measurable
      have hite : (fun y : Euc N =>
          if t • σ + (1 - t) • y ∈ Ω then
            (fracLapHalf s (bubbleU s) y) ^ 2 • (t • σ + (1 - t) • y)
          else 0) = {y : Euc N | t • σ + (1 - t) • y ∈ Ω}.indicator
            (fun y => (fracLapHalf s (bubbleU s) y) ^ 2 • (t • σ + (1 - t) • y)) := by
        ext y; simp [Set.indicator]
      rw [hite]
      exact (hm_fun.indicator hm_set).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
      by_cases hmem : t • σ + (1 - t) • y ∈ Ω
      · rw [if_pos hmem, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_le _ hmem) (sq_nonneg _)
      · rw [if_neg hmem, norm_zero]
        exact mul_nonneg hM_nn (sq_nonneg _)
    · refine Eventually.of_forall fun y => ?_
      have hev1 : (fun t : ℝ =>
          if t • σ + (1 - t) • y ∈ Ω then
            (fracLapHalf s (bubbleU s) y) ^ 2 • (t • σ + (1 - t) • y)
          else 0) =ᶠ[nhdsWithin (1 : ℝ) (Iio 1)]
          fun t => (fracLapHalf s (bubbleU s) y) ^ 2 • (t • σ + (1 - t) • y) := by
        filter_upwards [hpt y (hΩ_open.mem_nhds hσΩ)] with t ht
        have ht' : t • σ + (1 - t) • y ∈ Ω := ht
        rw [if_pos ht']
      exact (tendsto_const_nhds.smul (hpt y)).congr' hev1.symm

lemma fracLapHalf_cutoff_sub {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs0 : 0 < s) (hsN : s < (N : ℝ) / 2)
    {σ : Euc N} (hσ : ‖σ‖ = 1) {φ : Euc N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hφ_bdd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφ_one : ∀ x ∈ Metric.ball σ δ, φ x = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (1 - δ / 2) 1) (x : Euc N) :
    fracLapHalf s (fun y => φ y * struweU s σ t y) x =
      fracLapHalf s (struweU s σ t) x -
        fracLapHalf s (fun y => (1 - φ y) * struweU s σ t y) x := by
  set m := ⌊s / 2⌋₊
  set r := s - 2 * (m : ℝ)
  have ⟨hr0, hr2⟩ := floor_half_rem hs0
  have hε : 0 < 1 - t := by linarith [ht.2]
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) (struweU s σ t) := contDiff_struweU ht.2 σ
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y => (1 - φ y) * struweU s σ t y) :=
    (contDiff_const.sub hφ_smooth).mul hu_cd
  have hsplit : (fun y => φ y * struweU s σ t y) =
      fun y => struweU s σ t y - (1 - φ y) * struweU s σ t y := by
    ext y; ring
  rw [hsplit]
  unfold fracLapHalf
  rw [negLaplacian_iterate_sub m (contDiff_of_top_nat hu_cd _) (contDiff_of_top_nat hw_cd _)]
  obtain ⟨_, _, hwb, _⟩ :=
    exists_uniform_cutoff_error_bound hN hs0 hsN hσ hδ hφ_smooth hφ_cs hφ_bdd hφ_one
  obtain ⟨Mw0, Mw2, hMw0, hMw2⟩ := hwb t ht
  -- Uniform C^2_b bounds for `negLaplacian^[m] (struweU s σ t)` from `bubble_iterated_decay`
  obtain ⟨C0, C2, hC0, hC2, hg0, hg2⟩ := bubble_iterated_decay (N := N) hs0 hsN
  set p := (N : ℝ) - s - r
  have hp0 : 0 < p := by
    have hrm : r ≤ s := by
      have : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
      linarith
    simp only [p]; linarith
  have hsc : negLaplacian^[m] (struweU s σ t) =
      fun y => ((1 - t) ^ (-(((N : ℝ) - 2 * s) / 2)) * (1 - t)⁻¹ ^ (2 * m)) *
        negLaplacian^[m] (bubbleU s) ((1 - t)⁻¹ • (y - t • σ)) := by
    have hfun : struweU s σ t =
        fun y => (1 - t) ^ (-(((N : ℝ) - 2 * s) / 2)) *
          bubbleU s ((1 - t)⁻¹ • (y - t • σ)) := funext (struweU_eq_scaled_bubbleU ht.2 σ)
    have hcd_comp : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : Euc N => bubbleU s ((1 - t)⁻¹ • (y - t • σ))) :=
      (contDiff_bubbleU s).comp ((contDiff_id.sub contDiff_const).const_smul (1 - t)⁻¹)
    rw [hfun, negLaplacian_iterate_const_mul m _ (contDiff_of_top_nat hcd_comp (2 * m)),
      negLaplacian_iterate_comp_affine m (contDiff_of_top_nat (contDiff_bubbleU s) (2 * m))
        (1 - t)⁻¹ (t • σ)]
    ext y; ring
  set sc : ℝ := (1 - t) ^ (-(((N : ℝ) - 2 * s) / 2)) * (1 - t)⁻¹ ^ (2 * m)
  have hsc_nn : 0 ≤ sc := by positivity
  have hMu0 : ∀ y, |negLaplacian^[m] (struweU s σ t) y| ≤ sc * C0 := by
    intro y
    rw [hsc, abs_mul, abs_of_nonneg hsc_nn]
    refine mul_le_mul_of_nonneg_left ?_ hsc_nn
    have h1 : (1 + ‖(1 - t)⁻¹ • (y - t • σ)‖) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ((1 - t)⁻¹ • (y - t • σ))])
        (by linarith)
    nlinarith [hg0 ((1 - t)⁻¹ • (y - t • σ))]
  have hMu2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (negLaplacian^[m] (struweU s σ t))) y‖ ≤
      sc * (1 - t)⁻¹ ^ 2 * C2 := by
    intro y
    have hcdU : ContDiff ℝ 2 (negLaplacian^[m] (bubbleU (N := N) s)) :=
      contDiff_negLaplacian_iterate_nat m 2 (contDiff_of_top_nat (contDiff_bubbleU s) _)
    rw [hsc]
    have hcomp_cd : ContDiff ℝ 2
        (fun z : Euc N => negLaplacian^[m] (bubbleU s) ((1 - t)⁻¹ • (z - t • σ))) :=
      hcdU.comp ((contDiff_id.sub contDiff_const).const_smul (1 - t)⁻¹)
    rw [norm_fderiv_fderiv_const_mul sc hcomp_cd y, abs_of_nonneg hsc_nn, norm_fderiv_fderiv_eq]
    have htr : iteratedFDeriv ℝ 2
        (fun z : Euc N => negLaplacian^[m] (bubbleU s) ((1 - t)⁻¹ • (z - t • σ))) y =
        iteratedFDeriv ℝ 2
          (fun z : Euc N => negLaplacian^[m] (bubbleU s) ((1 - t)⁻¹ • z)) (y - t • σ) := by
      have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) 2 (-(t • σ)) y
        (f := fun z : Euc N => negLaplacian^[m] (bubbleU s) ((1 - t)⁻¹ • z))
      simpa [sub_eq_add_neg] using this
    rw [htr, congr_fun (iteratedFDeriv_comp_const_smul (1 - t)⁻¹ hcdU) (y - t • σ),
      norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 hε.le) 2),
      ← norm_fderiv_fderiv_eq, mul_assoc sc]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.2 hε.le) 2)) hsc_nn
    have h1 : (1 + ‖(1 - t)⁻¹ • (y - t • σ)‖) ^ (-(p + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ((1 - t)⁻¹ • (y - t • σ))])
        (by linarith)
    nlinarith [hg2 ((1 - t)⁻¹ • (y - t • σ))]
  exact fracLapHalfStep_sub hN hr0 hr2
    (M0 := max (sc * C0) Mw0) (M2 := max (sc * (1 - t)⁻¹ ^ 2 * C2) Mw2)
    (contDiff_negLaplacian_iterate_nat m 2 (contDiff_of_top_nat hu_cd _))
    (contDiff_negLaplacian_iterate_nat m 2 (contDiff_of_top_nat hw_cd _))
    (fun y => le_trans (hMu0 y) (le_max_left _ _))
    (fun y => le_trans (hMu2 y) (le_max_left _ _))
    (fun y => le_trans (hMw0 y) (le_max_right _ _))
    (fun y => le_trans (hMw2 y) (le_max_right _ _)) x

lemma part1_asymptotics {N : ℕ} {s : ℝ} {Ω : Set (Euc N)} {σ : Euc N}
    {φ : Euc N → ℝ} {δ : ℝ}
    (hN : 1 ≤ N) (hs0 : 0 < s) (hsN : s < (N : ℝ) / 2)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hσ : ‖σ‖ = 1)
    (hδ : 0 < δ) (hballΩ : Metric.ball σ δ ⊆ Ω)
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hφ_bdd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφ_one : ∀ x ∈ Metric.ball σ δ, φ x = 1) :
    0 < fracSobolevConst N s ∧
    Tendsto (fun t => fracEnergy s Ω (struweV s φ σ t))
      (nhdsWithin 1 (Iio 1)) (nhds (fracSobolevConst N s)) ∧
    Tendsto (fun t => fracBarycenter s Ω (struweV s φ σ t))
      (nhdsWithin 1 (Iio 1)) (nhds (fracSobolevConst N s • σ)) ∧
    Tendsto (fun t => (fracEnergy s Ω (struweV s φ σ t))⁻¹ •
        fracBarycenter s Ω (struweV s φ σ t))
      (nhdsWithin 1 (Iio 1)) (nhds σ) := by
  have hS_pos : 0 < fracSobolevConst N s := fracSobolevConst_pos hN hs0 hsN
  have hσΩ : σ ∈ Ω := hballΩ (Metric.mem_ball_self hδ)
  obtain ⟨hE_U, hB_U⟩ := tendsto_energy_and_barycenter_struweU hN hs0 hsN hΩ_open hΩ_bdd hσΩ
  have hCN := tendsto_critNorm_cutoff hN hsN hδ hφ_smooth.continuous hφ_bdd hφ_one
  have hCN_pos : 0 < critNorm s (bubbleU (N := N) s) := (integrable_critExp_bubbleU hN hsN).2
  obtain ⟨C0, hC0, _, hcut_pt⟩ :=
    exists_uniform_cutoff_error_bound hN hs0 hsN hσ hδ hφ_smooth hφ_cs hφ_bdd hφ_one
  obtain ⟨MΩ, hMΩ⟩ := hΩ_bdd.subset_closedBall (0 : Euc N)
  set M := max MΩ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_le : ∀ x ∈ Ω, ‖x‖ ≤ M := fun x hx =>
    le_trans (by simpa [Metric.mem_closedBall] using hMΩ hx) (le_max_left _ _)
  have hvol_fin : volume Ω ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hMΩ) ?_)
    exact measure_closedBall_lt_top
  obtain ⟨hU_int, hU_cont⟩ := integrable_sq_fracLapHalf_bubbleU hN hs0 hsN
  set η : ℝ → ℝ := fun t => C0 * (1 - t) ^ (((N : ℝ) - 2 * s) / 2)
  have hη_tendsto : Tendsto η (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => (1 : ℝ) - t) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => (1 : ℝ) - t) := continuous_const.sub continuous_id
      have := (hc.continuousAt (x := (1 : ℝ))).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    have hα : 0 < ((N : ℝ) - 2 * s) / 2 := by linarith
    have h2 : Tendsto (fun t : ℝ => (1 - t) ^ (((N : ℝ) - 2 * s) / 2))
        (nhdsWithin 1 (Iio 1)) (nhds (0 ^ (((N : ℝ) - 2 * s) / 2))) :=
      h1.rpow_const (Or.inr hα.le)
    rw [Real.zero_rpow hα.ne'] at h2
    simpa [η] using h2.const_mul C0
  -- Compare `φ * u_t` with `u_t` on `Ω` for `t ∈ (1 - δ/2, 1)`
  have hmem_Ioo : Set.Ioo (1 - δ / 2) 1 ∈ nhdsWithin (1 : ℝ) (Iio 1) :=
    Ioo_mem_nhdsLT (by linarith)
  have hdiff_bound : ∀ t ∈ Set.Ioo (1 - δ / 2) 1,
      |fracEnergy s Ω (fun y => φ y * struweU s σ t y) - fracEnergy s Ω (struweU s σ t)| ≤
        2 * η t * (volume.real Ω + fracEnergy s Ω (struweU s σ t)) + (η t) ^ 2 * volume.real Ω ∧
      ‖fracBarycenter s Ω (fun y => φ y * struweU s σ t y) - fracBarycenter s Ω (struweU s σ t)‖ ≤
        M * (2 * η t * (volume.real Ω + fracEnergy s Ω (struweU s σ t)) +
          (η t) ^ 2 * volume.real Ω) := by
    intro t ht
    have hε : 0 < 1 - t := by linarith [ht.2]
    have hη_nn : 0 ≤ η t := mul_nonneg hC0 (Real.rpow_nonneg hε.le _)
    set fu : Euc N → ℝ := fracLapHalf s (struweU s σ t)
    set fw : Euc N → ℝ := fracLapHalf s (fun y => (1 - φ y) * struweU s σ t y)
    set fv : Euc N → ℝ := fracLapHalf s (fun y => φ y * struweU s σ t y)
    have hfv_eq : ∀ x, fv x = fu x - fw x :=
      fun x => fracLapHalf_cutoff_sub hN hs0 hsN hσ hδ hφ_smooth hφ_cs hφ_bdd hφ_one ht x
    have hfu_cont : Continuous fu := by
      have : fu = fun x => (1 - t) ^ (-(N : ℝ) / 2) *
          fracLapHalf s (bubbleU s) ((1 - t)⁻¹ • (x - t • σ)) :=
        funext (fracLapHalf_struweU ht.2 σ)
      rw [this]
      have haff : Continuous (fun x : Euc N => (1 - t)⁻¹ • (x - t • σ)) :=
        (continuous_id.sub continuous_const).const_smul (1 - t)⁻¹
      exact continuous_const.mul (hU_cont.comp haff)
    have hfw_cont : Continuous fw := by
      obtain ⟨_, _, hwb, _⟩ :=
        exists_uniform_cutoff_error_bound hN hs0 hsN hσ hδ hφ_smooth hφ_cs hφ_bdd hφ_one
      obtain ⟨Mw0, Mw2, hMw0, hMw2⟩ := hwb t ht
      have ⟨hr0, hr2⟩ := floor_half_rem hs0
      have hw_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y => (1 - φ y) * struweU s σ t y) :=
        (contDiff_const.sub hφ_smooth).mul (contDiff_struweU ht.2 σ)
      exact continuous_fracLapHalfStep hN hr0 hr2
        (contDiff_negLaplacian_iterate_nat ⌊s / 2⌋₊ 2 (contDiff_of_top_nat hw_cd _)) hMw0 hMw2
    have hfv_cont : Continuous fv := by
      have : fv = fun x => fu x - fw x := funext hfv_eq
      rw [this]; exact hfu_cont.sub hfw_cont
    have hfu2_int : IntegrableOn (fun x => (fu x) ^ 2) Ω := by
      have hfu2_univ : Integrable (fun x : Euc N => (fu x) ^ 2) := by
        have h1 : (fun x : Euc N => (fu x) ^ 2) = fun x =>
            (1 - t) ^ (-(N : ℝ)) * (fracLapHalf s (bubbleU s) ((1 - t)⁻¹ • (x - t • σ))) ^ 2 := by
          ext x
          simp only [fu, fracLapHalf_struweU ht.2 σ, mul_pow]
          congr 1
          rw [← Real.rpow_natCast ((1 - t) ^ _) 2, ← Real.rpow_mul hε.le]
          congr 1; push_cast; ring
        rw [h1]
        have h2 : Integrable (fun x : Euc N =>
            (fracLapHalf s (bubbleU s) ((1 - t)⁻¹ • x)) ^ 2) :=
          hU_int.comp_smul (inv_ne_zero hε.ne')
        exact (h2.comp_sub_right (t • σ)).const_mul _
      exact hfu2_univ.integrableOn
    have hpt_diff : ∀ x : Euc N,
        |(fv x) ^ 2 - (fu x) ^ 2| ≤ 2 * η t * (1 + (fu x) ^ 2) + (η t) ^ 2 := by
      intro x
      have h1 : (fv x) ^ 2 - (fu x) ^ 2 = -2 * fu x * fw x + (fw x) ^ 2 := by
        rw [hfv_eq x]; ring
      rw [h1]
      have hfw_le : |fw x| ≤ η t := hcut_pt t ht x
      have hfu_le : |fu x| ≤ 1 + (fu x) ^ 2 := by
        nlinarith [sq_abs (fu x), sq_nonneg (|fu x| - 1 / 2)]
      have hfw2_le : (fw x) ^ 2 ≤ (η t) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hfw_le 2
      calc |-2 * fu x * fw x + (fw x) ^ 2|
          ≤ |-2 * fu x * fw x| + |(fw x) ^ 2| := abs_add_le _ _
        _ = 2 * |fu x| * |fw x| + (fw x) ^ 2 := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
              abs_of_nonneg (sq_nonneg (fw x))]
        _ ≤ 2 * (1 + (fu x) ^ 2) * η t + (η t) ^ 2 := by
            have hprod : 2 * |fu x| * |fw x| ≤ 2 * (1 + (fu x) ^ 2) * η t :=
              mul_le_mul (by linarith) hfw_le (abs_nonneg _) (by positivity)
            linarith
        _ = 2 * η t * (1 + (fu x) ^ 2) + (η t) ^ 2 := by ring
    have h1fu_int : IntegrableOn (fun x : Euc N => (1 : ℝ) + (fu x) ^ 2) Ω :=
      (integrableOn_const (hs := hvol_fin)).add hfu2_int
    have hdom_int : IntegrableOn (fun x : Euc N => 2 * η t * (1 + (fu x) ^ 2) + (η t) ^ 2) Ω :=
      (h1fu_int.const_mul (2 * η t)).add (integrableOn_const (hs := hvol_fin))
    have hfv2_int : IntegrableOn (fun x => (fv x) ^ 2) Ω := by
      have hdiff_int : IntegrableOn (fun x => (fv x) ^ 2 - (fu x) ^ 2) Ω :=
        hdom_int.mono' ((hfv_cont.pow 2).sub (hfu_cont.pow 2)).aestronglyMeasurable
          (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hpt_diff x)
      have heq : (fun x => (fv x) ^ 2) = fun x => ((fv x) ^ 2 - (fu x) ^ 2) + (fu x) ^ 2 := by
        ext x; ring
      rw [heq]; exact hdiff_int.add hfu2_int
    have hdom_val : ∫ x in Ω, (2 * η t * (1 + (fu x) ^ 2) + (η t) ^ 2) =
        2 * η t * (volume.real Ω + fracEnergy s Ω (struweU s σ t)) + (η t) ^ 2 * volume.real Ω := by
      rw [integral_add (h1fu_int.const_mul (2 * η t))
          (integrableOn_const (C := (η t) ^ 2) (hs := hvol_fin)),
        integral_const_mul,
        integral_add (integrableOn_const (C := (1 : ℝ)) (hs := hvol_fin)) hfu2_int,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
      change 2 * η t * (volume.real Ω + fracEnergy s Ω (struweU s σ t)) +
        volume.real Ω * (η t) ^ 2 = _
      ring
    constructor
    · change |(∫ x in Ω, (fv x) ^ 2) - ∫ x in Ω, (fu x) ^ 2| ≤ _
      rw [← integral_sub hfv2_int hfu2_int, ← Real.norm_eq_abs]
      have hsub_int : IntegrableOn (fun x => (fv x) ^ 2 - (fu x) ^ 2) Ω := hfv2_int.sub hfu2_int
      calc ‖∫ x in Ω, ((fv x) ^ 2 - (fu x) ^ 2)‖
          ≤ ∫ x in Ω, ‖(fv x) ^ 2 - (fu x) ^ 2‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, (2 * η t * (1 + (fu x) ^ 2) + (η t) ^ 2) :=
            setIntegral_mono_on hsub_int.norm hdom_int hΩ_open.measurableSet
              (fun x _ => by simpa [Real.norm_eq_abs] using hpt_diff x)
        _ = _ := hdom_val
    · have hfv_b_int : IntegrableOn (fun x => (fv x) ^ 2 • x) Ω :=
        (hfv2_int.const_mul M).mono' ((hfv_cont.pow 2).smul continuous_id).aestronglyMeasurable
          ((ae_restrict_iff' hΩ_open.measurableSet).2 (Eventually.of_forall fun x hx => by
            rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hM_le x hx) (sq_nonneg _)))
      have hfu_b_int : IntegrableOn (fun x => (fu x) ^ 2 • x) Ω :=
        (hfu2_int.const_mul M).mono' ((hfu_cont.pow 2).smul continuous_id).aestronglyMeasurable
          ((ae_restrict_iff' hΩ_open.measurableSet).2 (Eventually.of_forall fun x hx => by
            rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hM_le x hx) (sq_nonneg _)))
      change ‖(∫ x in Ω, (fv x) ^ 2 • x) - ∫ x in Ω, (fu x) ^ 2 • x‖ ≤ _
      rw [← integral_sub hfv_b_int hfu_b_int]
      calc ‖∫ x in Ω, ((fv x) ^ 2 • x - (fu x) ^ 2 • x)‖
          ≤ ∫ x in Ω, ‖(fv x) ^ 2 • x - (fu x) ^ 2 • x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, M * (2 * η t * (1 + (fu x) ^ 2) + (η t) ^ 2) := by
            refine setIntegral_mono_on (hfv_b_int.sub hfu_b_int).norm (hdom_int.const_mul M)
              hΩ_open.measurableSet fun x hx => ?_
            rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul (hM_le x hx) (hpt_diff x) (abs_nonneg _) hM_nn
        _ = M * ∫ x in Ω, (2 * η t * (1 + (fu x) ^ 2) + (η t) ^ 2) := integral_const_mul _ _
        _ = _ := by rw [hdom_val]
  have herr_tendsto : Tendsto
      (fun t => 2 * η t * (volume.real Ω + fracEnergy s Ω (struweU s σ t)) +
        (η t) ^ 2 * volume.real Ω) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h1 := ((hη_tendsto.const_mul 2).mul
      ((tendsto_const_nhds (x := volume.real Ω)).add hE_U)).add
      ((hη_tendsto.pow 2).mul (tendsto_const_nhds (x := volume.real Ω)))
    simpa using h1
  have hE_cut : Tendsto (fun t => fracEnergy s Ω (fun y => φ y * struweU s σ t y))
      (nhdsWithin 1 (Iio 1)) (nhds (∫ y : Euc N, (fracLapHalf s (bubbleU s) y) ^ 2)) := by
    have hdiff0 : Tendsto
        (fun t => fracEnergy s Ω (fun y => φ y * struweU s σ t y) - fracEnergy s Ω (struweU s σ t))
        (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ herr_tendsto
      filter_upwards [hmem_Ioo] with t ht
      simpa [Real.norm_eq_abs] using (hdiff_bound t ht).1
    have := hdiff0.add hE_U
    simpa using this
  have hB_cut : Tendsto (fun t => fracBarycenter s Ω (fun y => φ y * struweU s σ t y))
      (nhdsWithin 1 (Iio 1))
      (nhds ((∫ y : Euc N, (fracLapHalf s (bubbleU s) y) ^ 2) • σ)) := by
    have hdiff0 : Tendsto
        (fun t => fracBarycenter s Ω (fun y => φ y * struweU s σ t y) -
          fracBarycenter s Ω (struweU s σ t))
        (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using herr_tendsto.const_mul M)
      filter_upwards [hmem_Ioo] with t ht
      exact (hdiff_bound t ht).2
    have := hdiff0.add hB_U
    simpa using this
  -- Relate `struweV` to `φ * struweU` by dividing by `critNorm ^ 2`
  have hE_V : Tendsto (fun t => fracEnergy s Ω (struweV s φ σ t))
      (nhdsWithin 1 (Iio 1)) (nhds (fracSobolevConst N s)) := by
    have hev : (fun t => fracEnergy s Ω (struweV s φ σ t)) =ᶠ[nhdsWithin 1 (Iio 1)]
        fun t => fracEnergy s Ω (fun y => φ y * struweU s σ t y) /
          (critNorm s (fun y => φ y * struweU s σ t y)) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold fracEnergy struweV
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y => φ y * struweU s σ t y) :=
        hφ_smooth.mul (contDiff_struweU ht σ)
      have hfun : (fun x => (fracLapHalf s (fun y =>
          (φ y * struweU s σ t y) / critNorm s (fun z => φ z * struweU s σ t z)) x) ^ 2) =
          fun x => (critNorm s (fun z => φ z * struweU s σ t z))⁻¹ ^ 2 *
            (fracLapHalf s (fun y => φ y * struweU s σ t y) x) ^ 2 := by
        ext x
        have hmul : (fun y => (φ y * struweU s σ t y) /
            critNorm s (fun z => φ z * struweU s σ t z)) =
            fun y => (critNorm s (fun z => φ z * struweU s σ t z))⁻¹ *
              (φ y * struweU s σ t y) := by
          ext y; ring
        rw [hmul, fracLapHalf_const_mul _ hcd x, mul_pow]
      rw [hfun, integral_const_mul, inv_pow, div_eq_mul_inv, mul_comm]
    rw [tendsto_congr' hev]
    exact hE_cut.div (hCN.pow 2) (pow_ne_zero 2 hCN_pos.ne')
  have hB_V : Tendsto (fun t => fracBarycenter s Ω (struweV s φ σ t))
      (nhdsWithin 1 (Iio 1)) (nhds (fracSobolevConst N s • σ)) := by
    have hev : (fun t => fracBarycenter s Ω (struweV s φ σ t)) =ᶠ[nhdsWithin 1 (Iio 1)]
        fun t => ((critNorm s (fun y => φ y * struweU s σ t y)) ^ 2)⁻¹ •
          fracBarycenter s Ω (fun y => φ y * struweU s σ t y) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold fracBarycenter struweV
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y => φ y * struweU s σ t y) :=
        hφ_smooth.mul (contDiff_struweU ht σ)
      have hfun : (fun x => (fracLapHalf s (fun y =>
          (φ y * struweU s σ t y) / critNorm s (fun z => φ z * struweU s σ t z)) x) ^ 2 • x) =
          fun x => ((critNorm s (fun z => φ z * struweU s σ t z)) ^ 2)⁻¹ •
            ((fracLapHalf s (fun y => φ y * struweU s σ t y) x) ^ 2 • x) := by
        ext x
        have hmul : (fun y => (φ y * struweU s σ t y) /
            critNorm s (fun z => φ z * struweU s σ t z)) =
            fun y => (critNorm s (fun z => φ z * struweU s σ t z))⁻¹ *
              (φ y * struweU s σ t y) := by
          ext y; ring
        rw [hmul, fracLapHalf_const_mul _ hcd x, mul_pow, inv_pow, smul_smul]
      rw [hfun, integral_smul]
    rw [tendsto_congr' hev]
    have ht1 := ((hCN.pow 2).inv₀ (pow_ne_zero 2 hCN_pos.ne')).smul hB_cut
    convert ht1 using 1
    rw [smul_smul, fracSobolevConst, div_eq_inv_mul]
  have hNorm_V : Tendsto (fun t => (fracEnergy s Ω (struweV s φ σ t))⁻¹ •
      fracBarycenter s Ω (struweV s φ σ t)) (nhdsWithin 1 (Iio 1)) (nhds σ) := by
    have ht1 := (hE_V.inv₀ hS_pos.ne').smul hB_V
    simpa [smul_smul, inv_mul_cancel₀ hS_pos.ne'] using ht1
  exact ⟨hS_pos, hE_V, hB_V, hNorm_V⟩

/-! ### Section 6: Part 2 — Explicit `N = 6, s = 2` disproof of unnormalized convergence -/

lemma critNorm_bubbleU_six_two_sq_lt :
    (critNorm (N := 6) 2 (bubbleU (N := 6) 2)) ^ 2 < 1.66 := by
  have hce : critExp 6 2 = 6 := by unfold critExp; norm_num
  have hU_eq : ∀ y : Euc 6, |bubbleU (N := 6) 2 y| ^ (6 : ℝ) = ((1 : ℝ) + ‖y‖ ^ 2)⁻¹ ^ 6 := by
    intro y
    unfold bubbleU
    have hexp : -((((6 : ℕ) : ℝ) - 2 * 2) / 2) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, abs_of_pos (inv_pos.2 (by positivity))]
    exact Real.rpow_natCast _ 6
  have hInt_pi : (∫ y : Euc 6, |bubbleU (N := 6) 2 y| ^ critExp 6 2) =
      ∫ x : Fin 6 → ℝ, ((1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2)⁻¹ ^ 6 := by
    rw [hce]
    simp_rw [hU_eq]
    have hmp :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 6)).symm.integral_comp'
        (g := fun y : Euc 6 => ((1 : ℝ) + ‖y‖ ^ 2)⁻¹ ^ 6)
    rw [← hmp]
    congr 1; ext x
    simp only [MeasurableEquiv.symm_symm]
    have hsq : ‖(MeasurableEquiv.toLp 2 (Fin 6 → ℝ)) x‖ ^ 2 = ∑ i : Fin 6, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]
  have hamgm : ∀ x : Fin 6 → ℝ,
      ((1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2)⁻¹ ^ 6 ≤
        (6 : ℝ)⁻¹ ^ 6 * ∏ i : Fin 6, ((1 / 6 : ℝ) + (x i) ^ 2)⁻¹ := by
    intro x
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 6)), (0 : ℝ) ≤ 1 / 6 := fun _ _ => by norm_num
    have hwsum : ∑ _i ∈ (Finset.univ : Finset (Fin 6)), (1 / 6 : ℝ) = 1 := by norm_num
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ (1 / 6 : ℝ) + (x i) ^ 2 :=
      fun _ _ => by positivity
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ => (1 / 6 : ℝ)) (fun i => (1 / 6 : ℝ) + (x i) ^ 2) hw hwsum hz
    have hrhs : ∑ i : Fin 6, (1 / 6 : ℝ) * ((1 / 6 : ℝ) + (x i) ^ 2) =
        ((1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2) / 6 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      norm_num; ring
    rw [hrhs] at hgm
    have hpow6 : (∏ i : Fin 6, ((1 / 6 : ℝ) + (x i) ^ 2) ^ (1 / 6 : ℝ)) ^ 6 ≤
        (((1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2) / 6) ^ 6 :=
      pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hgm 6
    have hlhs : (∏ i : Fin 6, ((1 / 6 : ℝ) + (x i) ^ 2) ^ (1 / 6 : ℝ)) ^ 6 =
        ∏ i : Fin 6, ((1 / 6 : ℝ) + (x i) ^ 2) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hlhs] at hpow6
    have hprod_pos : 0 < ∏ i : Fin 6, ((1 / 6 : ℝ) + (x i) ^ 2) :=
      Finset.prod_pos fun _ _ => by positivity
    have hinv := inv_anti₀ hprod_pos hpow6
    rw [div_pow, inv_div, ← Finset.prod_inv_distrib] at hinv
    have h6 : (6 : ℝ) ^ 6 * (((1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2) ^ 6)⁻¹ ≤
        ∏ i : Fin 6, ((1 / 6 : ℝ) + (x i) ^ 2)⁻¹ := by
      simpa [div_eq_mul_inv, mul_comm] using hinv
    calc ((1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2)⁻¹ ^ 6
        = (6 : ℝ)⁻¹ ^ 6 * ((6 : ℝ) ^ 6 * (((1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2) ^ 6)⁻¹) := by
          rw [inv_pow]; field_simp
      _ ≤ (6 : ℝ)⁻¹ ^ 6 * ∏ i : Fin 6, ((1 / 6 : ℝ) + (x i) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
  have h1d_int : Integrable (fun t : ℝ => ((1 / 6 : ℝ) + t ^ 2)⁻¹) := by
    have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
    have hcomp : Integrable (fun t : ℝ => (1 + (Real.sqrt 6 * t) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' h6.ne'
    have hfun : (fun t : ℝ => ((1 / 6 : ℝ) + t ^ 2)⁻¹) =
        fun t => 6 * (1 + (Real.sqrt 6 * t) ^ 2)⁻¹ := by
      ext t
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      field_simp
    rw [hfun]; exact hcomp.const_mul 6
  have h1d_val : ∫ t : ℝ, ((1 / 6 : ℝ) + t ^ 2)⁻¹ = Real.sqrt 6 * Real.pi := by
    have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
    have hfun : (fun t : ℝ => ((1 / 6 : ℝ) + t ^ 2)⁻¹) =
        fun t => 6 * (1 + (Real.sqrt 6 * t) ^ 2)⁻¹ := by
      ext t
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      field_simp
    rw [hfun, integral_const_mul]
    have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ)
      (fun u : ℝ => (1 + u ^ 2)⁻¹) (Real.sqrt 6) (hR := h6.le)
    simp only [Module.finrank_self, pow_one, smul_eq_mul, integral_univ_inv_one_add_sq] at hcomp
    rw [hcomp]
    have hsq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    field_simp [h6.ne']
    nlinarith
  have hprod_int : Integrable (fun x : Fin 6 → ℝ => ∏ i : Fin 6, ((1 / 6 : ℝ) + (x i) ^ 2)⁻¹) :=
    Integrable.fintype_prod fun _ => h1d_int
  have hLHS_int : Integrable (fun x : Fin 6 → ℝ => ((1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2)⁻¹ ^ 6) := by
    refine (hprod_int.const_mul ((6 : ℝ)⁻¹ ^ 6)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hpos : ∀ x : Fin 6 → ℝ, (1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2 ≠ 0 := fun x =>
        ne_of_gt (by
          have hnn : 0 ≤ ∑ i : Fin 6, (x i) ^ 2 :=
            Finset.sum_nonneg fun i _ => sq_nonneg (x i)
          linarith)
      exact (((continuous_const.add (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).pow 2)).inv₀ hpos).pow 6).aestronglyMeasurable
    · have hnn : 0 ≤ (1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2 := by
        have hsum : 0 ≤ ∑ i : Fin 6, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
        linarith
      rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 hnn) 6)]
      exact hamgm x
  have hInt_le : (∫ y : Euc 6, |bubbleU (N := 6) 2 y| ^ critExp 6 2) ≤ (Real.pi ^ 2 / 6) ^ 3 := by
    rw [hInt_pi]
    calc ∫ x : Fin 6 → ℝ, ((1 : ℝ) + ∑ i : Fin 6, (x i) ^ 2)⁻¹ ^ 6
        ≤ ∫ x : Fin 6 → ℝ, (6 : ℝ)⁻¹ ^ 6 * ∏ i : Fin 6, ((1 / 6 : ℝ) + (x i) ^ 2)⁻¹ :=
          integral_mono hLHS_int (hprod_int.const_mul _) hamgm
      _ = (6 : ℝ)⁻¹ ^ 6 * (∫ t : ℝ, ((1 / 6 : ℝ) + t ^ 2)⁻¹) ^ 6 := by
          rw [integral_const_mul,
            integral_fintype_prod_volume_eq_pow (f := fun t : ℝ => ((1 / 6 : ℝ) + t ^ 2)⁻¹)]
          simp
      _ = (6 : ℝ)⁻¹ ^ 6 * (Real.sqrt 6 * Real.pi) ^ 6 := by rw [h1d_val]
      _ = (Real.pi ^ 2 / 6) ^ 3 := by
          rw [mul_pow]
          have hsq6 : Real.sqrt 6 ^ 6 = 216 := by
            calc Real.sqrt 6 ^ 6 = (Real.sqrt 6 ^ 2) ^ 3 := by ring
              _ = 6 ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
              _ = 216 := by norm_num
          rw [hsq6]; ring
  rw [hce] at hInt_le
  unfold critNorm
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity), hce]
  have hexp : 1 / (6 : ℝ) * (2 : ℕ) = 1 / 3 := by norm_num
  rw [hexp]
  have h1 : (∫ y : Euc 6, |bubbleU (N := 6) 2 y| ^ (6 : ℝ)) ^ (1 / 3 : ℝ) ≤
      ((Real.pi ^ 2 / 6) ^ 3) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hInt_le (by norm_num)
  have h2 : ((Real.pi ^ 2 / 6) ^ 3) ^ (1 / 3 : ℝ) = Real.pi ^ 2 / 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h3 : Real.pi ^ 2 / 6 < 1.66 := by nlinarith [Real.pi_pos]
  linarith

lemma integral_sq_fracLapHalf_bubbleU_six_two_gt :
    (2 : ℝ) < ∫ y : Euc 6, (fracLapHalf 2 (bubbleU (N := 6) 2) y) ^ 2 := by
  have hfloor : ⌊(2 : ℝ) / 2⌋₊ = 1 := by norm_num
  have hform : ∀ y : Euc 6,
      fracLapHalf 2 (bubbleU (N := 6) 2) y =
        4 * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) + 8 * (1 + ‖y‖ ^ 2) ^ (-3 : ℝ) := by
    intro y
    unfold fracLapHalf fracLapHalfStep
    rw [hfloor]
    simp only [Nat.cast_one, mul_one, sub_self, ↓reduceIte, Function.iterate_one]
    have hU : bubbleU (N := 6) 2 = fun z : Euc 6 => (1 + ‖z‖ ^ 2) ^ (-(1 : ℝ)) := by
      ext z; unfold bubbleU; congr 1; norm_num
    rw [hU, negLaplacian_one_add_norm_sq_rpow]
    norm_num
  have hInt_pi : (∫ y : Euc 6, (fracLapHalf 2 (bubbleU (N := 6) 2) y) ^ 2) =
      ∫ x : Fin 6 → ℝ,
        (4 * (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-2 : ℝ) +
          8 * (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-3 : ℝ)) ^ 2 := by
    simp_rw [hform]
    have hmp :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 6)).symm.integral_comp'
        (g := fun y : Euc 6 =>
          (4 * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) + 8 * (1 + ‖y‖ ^ 2) ^ (-3 : ℝ)) ^ 2)
    rw [← hmp]
    congr 1; ext x
    simp only [MeasurableEquiv.symm_symm]
    have hsq : ‖(MeasurableEquiv.toLp 2 (Fin 6 → ℝ)) x‖ ^ 2 = ∑ i : Fin 6, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]
  have hRHS_int : Integrable (fun x : Fin 6 → ℝ =>
      (4 * (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-2 : ℝ) +
        8 * (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-3 : ℝ)) ^ 2) := by
    have horig := (integrable_sq_fracLapHalf_bubbleU (N := 6) (by omega)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < (6 : ℕ) / 2)).1
    have hmp := (PiLp.volume_preserving_toLp (Fin 6)).integrable_comp_of_integrable horig
    refine hmp.congr (Eventually.of_forall fun x => ?_)
    change (fracLapHalf 2 (bubbleU (N := 6) 2) (WithLp.toLp 2 x)) ^ 2 = _
    rw [hform]
    have hsq : ‖WithLp.toLp (2 : ENNReal) x‖ ^ 2 = ∑ i : Fin 6, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]
  set B1 : Set (Fin 6 → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 / 2 : ℝ) (1 / 2)
  set B2 : Set (Fin 6 → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  set c1 : ℝ := (144 / 125 : ℝ) ^ 2
  set c2 : ℝ := (36 / 343 : ℝ) ^ 2
  have hB1_meas : MeasurableSet B1 := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hB2_meas : MeasurableSet B2 := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hvol1 : volume B1 = 1 := by
    simp only [B1, volume_pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have hvol2 : volume B2 = 64 := by
    simp only [B2, volume_pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have hi2_int : Integrable (fun x : Fin 6 → ℝ => c2 * B2.indicator (1 : (Fin 6 → ℝ) → ℝ) x) := by
    rw [integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity : c2 ≠ 0)),
      integrable_indicator_iff hB2_meas]
    exact integrableOn_const (hs := by rw [hvol2]; exact ENNReal.ofNat_ne_top)
  have hi1_int : Integrable (fun x : Fin 6 → ℝ =>
      (c1 - c2) * B1.indicator (1 : (Fin 6 → ℝ) → ℝ) x) := by
    rw [integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by norm_num [c1, c2] : c1 - c2 ≠ 0)),
      integrable_indicator_iff hB1_meas]
    exact integrableOn_const (hs := by rw [hvol1]; exact ENNReal.one_ne_top)
  have hstep_int : Integrable (fun x : Fin 6 → ℝ =>
      c2 * B2.indicator (1 : (Fin 6 → ℝ) → ℝ) x +
        (c1 - c2) * B1.indicator (1 : (Fin 6 → ℝ) → ℝ) x) := hi2_int.add hi1_int
  have hpt : ∀ x : Fin 6 → ℝ,
      c2 * B2.indicator (1 : (Fin 6 → ℝ) → ℝ) x +
        (c1 - c2) * B1.indicator (1 : (Fin 6 → ℝ) → ℝ) x ≤
        (4 * (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-2 : ℝ) +
          8 * (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-3 : ℝ)) ^ 2 := by
    intro x
    have hval_ge : ∀ A : ℝ, 0 < A → (1 + ∑ i : Fin 6, (x i) ^ 2) ≤ A →
        (4 * A ^ (-2 : ℝ) + 8 * A ^ (-3 : ℝ)) ^ 2 ≤
          (4 * (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-2 : ℝ) +
            8 * (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-3 : ℝ)) ^ 2 := by
      intro A hA hle
      have hpos : 0 < 1 + ∑ i : Fin 6, (x i) ^ 2 := by
        have hnn : 0 ≤ ∑ i : Fin 6, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
        linarith
      have h2 : A ^ (-2 : ℝ) ≤ (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)
      have h3 : A ^ (-3 : ℝ) ≤ (1 + ∑ i : Fin 6, (x i) ^ 2) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    by_cases hx1 : x ∈ B1
    · have hx2 : x ∈ B2 := fun i _ =>
        ⟨by linarith [(hx1 i trivial).1], by linarith [(hx1 i trivial).2]⟩
      rw [Set.indicator_of_mem hx2, Set.indicator_of_mem hx1, Pi.one_apply]
      have hsum : 1 + ∑ i : Fin 6, (x i) ^ 2 ≤ 5 / 2 := by
        have hsq : ∀ i : Fin 6, (x i) ^ 2 ≤ 1 / 4 := fun i => by
          nlinarith [(hx1 i trivial).1, (hx1 i trivial).2]
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsq i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at this
        linarith
      have hge := hval_ge (5 / 2) (by norm_num) hsum
      have hc1_eq : (4 * (5 / 2 : ℝ) ^ (-2 : ℝ) + 8 * (5 / 2 : ℝ) ^ (-3 : ℝ)) ^ 2 = c1 := by
        simp only [c1]
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, show (-3 : ℝ) = -(3 : ℕ) by norm_num,
          Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
          Real.rpow_natCast, Real.rpow_natCast]
        norm_num
      rw [hc1_eq] at hge
      linarith
    · by_cases hx2 : x ∈ B2
      · rw [Set.indicator_of_mem hx2, Set.indicator_of_notMem hx1, Pi.one_apply]
        have hsum : 1 + ∑ i : Fin 6, (x i) ^ 2 ≤ 7 := by
          have hsq : ∀ i : Fin 6, (x i) ^ 2 ≤ 1 := fun i => by
            nlinarith [(hx2 i trivial).1, (hx2 i trivial).2]
          have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsq i
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat] at this
          linarith
        have hge := hval_ge 7 (by norm_num) hsum
        have hc2_eq : (4 * (7 : ℝ) ^ (-2 : ℝ) + 8 * (7 : ℝ) ^ (-3 : ℝ)) ^ 2 = c2 := by
          simp only [c2]
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, show (-3 : ℝ) = -(3 : ℕ) by norm_num,
            Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
            Real.rpow_natCast, Real.rpow_natCast]
          norm_num
        rw [hc2_eq] at hge
        linarith
      · rw [Set.indicator_of_notMem hx2, Set.indicator_of_notMem hx1]
        simp [sq_nonneg]
  rw [hInt_pi]
  have hmono := integral_mono hstep_int hRHS_int hpt
  have hstep_val : ∫ x : Fin 6 → ℝ,
      (c2 * B2.indicator (1 : (Fin 6 → ℝ) → ℝ) x +
        (c1 - c2) * B1.indicator (1 : (Fin 6 → ℝ) → ℝ) x) =
      c2 * 64 + (c1 - c2) * 1 := by
    rw [integral_add hi2_int hi1_int, integral_const_mul, integral_const_mul,
      integral_indicator_one hB2_meas, integral_indicator_one hB1_meas,
      Measure.real, Measure.real, hvol2, hvol1]
    simp
  have hnum : (2 : ℝ) < c2 * 64 + (c1 - c2) * 1 := by
    simp only [c1, c2]; norm_num
  linarith

lemma fracSobolevConst_six_two_gt_one : 1 < fracSobolevConst 6 2 := by
  unfold fracSobolevConst
  have hden_pos : 0 < (critNorm (N := 6) 2 (bubbleU (N := 6) 2)) ^ 2 :=
    pow_pos (integrable_critExp_bubbleU (N := 6) (by omega) (by norm_num)).2 2
  rw [one_lt_div hden_pos]
  linarith [critNorm_bubbleU_six_two_sq_lt, integral_sq_fracLapHalf_bubbleU_six_two_gt]

lemma part2_counterexample :
    ∃ (N : ℕ) (s : ℝ) (Ω : Set (Euc N)) (σ : Euc N) (φ : Euc N → ℝ) (δ : ℝ),
      1 ≤ N ∧ 0 < s ∧ s < (N : ℝ) / 2 ∧
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ‖σ‖ = 1 ∧
      0 < δ ∧ Metric.ball σ δ ⊆ Ω ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Ω ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x ∈ Metric.ball σ δ, φ x = 1) ∧
      ¬ Tendsto (fun t => fracBarycenter s Ω (struweV s φ σ t))
        (nhdsWithin 1 (Iio 1)) (nhds σ) := by
  set σ : Euc 6 := EuclideanSpace.single 0 (1 : ℝ)
  have hσ : ‖σ‖ = 1 := by simp [σ, PiLp.norm_single]
  set Ω : Set (Euc 6) := Metric.ball 0 2
  set b : ContDiffBump σ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hball_sub : Metric.ball σ (1 / 2) ⊆ Ω := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have := norm_add_le (x - σ) σ
    rw [sub_add_cancel, hσ] at this
    linarith
  have hball_δ : Metric.ball σ (1 / 4) ⊆ Ω :=
    Subset.trans (Metric.ball_subset_ball (by norm_num)) hball_sub
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (b : Euc 6 → ℝ) := b.contDiff
  have hφ_cs : HasCompactSupport (b : Euc 6 → ℝ) := b.hasCompactSupport
  have hφ_supp : Function.support (b : Euc 6 → ℝ) ⊆ Ω := by
    rw [b.support_eq]; exact hball_sub
  have hφ_bdd : ∀ x : Euc 6, 0 ≤ b x ∧ b x ≤ 1 := fun x => ⟨b.nonneg, b.le_one⟩
  have hφ_one : ∀ x ∈ Metric.ball σ (1 / 4), b x = 1 := fun x hx =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  refine ⟨6, 2, Ω, σ, b, 1 / 4, by omega, by norm_num, by norm_num,
    Metric.isOpen_ball, Metric.isBounded_ball, hσ, by norm_num, hball_δ,
    hφ_cd, hφ_cs, hφ_supp, hφ_bdd, hφ_one, ?_⟩
  intro hbad
  have hgood := (part1_asymptotics (N := 6) (s := 2) (by omega) (by norm_num) (by norm_num)
    Metric.isOpen_ball Metric.isBounded_ball hσ (by norm_num) hball_δ
    hφ_cd hφ_cs hφ_bdd hφ_one).2.2.1
  have hne : (nhdsWithin (1 : ℝ) (Iio 1)).NeBot := nhdsWithin_Iio_neBot (le_refl 1)
  have heq : fracSobolevConst 6 2 • σ = σ := tendsto_nhds_unique hgood hbad
  have hnorm_eq := congr_arg norm heq
  rw [norm_smul, hσ, mul_one, Real.norm_eq_abs,
    abs_of_pos (fracSobolevConst_pos (by omega) (by norm_num) (by norm_num))] at hnorm_eq
  linarith [fracSobolevConst_six_two_gt_one]

end

end OMA.P_mo_146057

theorem OMA.solution : type_of% @OMA.S_mo_146057.main :=
  ⟨fun _ _ _ _ _ _ hN hs0 hsN hΩo hΩb hσ hδ hbΩ hφs hφc _ hφb hφ1 =>
      OMA.P_mo_146057.part1_asymptotics hN hs0 hsN hΩo hΩb hσ hδ hbΩ hφs hφc hφb hφ1,
    OMA.P_mo_146057.part2_counterexample⟩
