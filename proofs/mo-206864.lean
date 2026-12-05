import OMAStatements.S_mo_206864
import Mathlib

/-!
# Proof refuting uniform continuity of the Nemytskii functional on `D^{1,2}(ℝ^N)` (`mo-206864`)

For `N ≥ 3` and critical exponent `p = 2N / (N - 2)`, we define
`F(x, t) = |t|^p * min 1 (max 0 ((‖x‖ + 1) * (t - 1)))`,
a smooth compactly supported bump `b` equal to `1` on `closedBall 0 1` and `0` outside
`ball 0 2`, translates `u k x = b (x - p k)` with `‖p k‖ = k + 2`, and
`v k x = (1 + 1 / (k + 1)) * u k x`.
Then `F x (u k x) = 0` everywhere while `F x (v k x) ≥ 1` on `closedBall (p k) 1`,
`‖∇ u k‖_{L²} = I₀`, `‖∇ v k‖_{L²} ≤ 4 * I₀`, and `‖∇ (u k - v k)‖_{L²} → 0`.
-/

namespace OMA.P_mo_206864

open MeasureTheory Filter Topology

private noncomputable def critExp (N : ℕ) : ℝ :=
  2 * (N : ℝ) / ((N : ℝ) - 2)

private lemma critExp_pos {N : ℕ} (hN : 3 ≤ N) : 0 < critExp N := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  dsimp [critExp]
  positivity

private noncomputable def Ffun (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  |t| ^ critExp N * min 1 (max 0 ((‖x‖ + 1) * (t - 1)))

private noncomputable def unitBump (N : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def unitDir (N : ℕ) (_hN : 3 ≤ N) : EuclideanSpace ℝ (Fin N) :=
  let e₀ := (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => if i.val = 0 then 1 else 0)
  (‖e₀‖)⁻¹ • e₀

private lemma unitDir_norm {N : ℕ} (hN : 3 ≤ N) : ‖unitDir N hN‖ = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => if i.val = 0 then 1 else 0)
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg
      (fun z : EuclideanSpace ℝ (Fin N) => EuclideanSpace.equiv (Fin N) ℝ z ⟨0, by omega⟩) h0
    simp [e₀] at hcoord
  have he₀_norm : ‖e₀‖ ≠ 0 := norm_ne_zero_iff.mpr he₀_ne
  change ‖(‖e₀‖)⁻¹ • e₀‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ he₀_norm]

private noncomputable def shiftPt (N : ℕ) (hN : 3 ≤ N) (k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  ((k : ℝ) + 2) • unitDir N hN

private lemma shiftPt_norm {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    ‖shiftPt N hN k‖ = (k : ℝ) + 2 := by
  dsimp [shiftPt]
  rw [norm_smul, unitDir_norm hN, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private noncomputable def uFun (N : ℕ) (hN : 3 ≤ N) (k : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  unitBump N (x - shiftPt N hN k)

private noncomputable def vFun (N : ℕ) (hN : 3 ≤ N) (k : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 + 1 / ((k : ℝ) + 1)) * uFun N hN k x

private lemma uFun_zero_outside {N : ℕ} (hN : 3 ≤ N) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Metric.closedBall (shiftPt N hN k) 2) :
    uFun N hN k x = 0 := by
  have hlt : 2 < dist (x - shiftPt N hN k) 0 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  exact (unitBump N).zero_of_le_dist hlt.le

private lemma Ffun_cont_t {N : ℕ} (hN : 3 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    Continuous (Ffun N x) := by
  have hp := (critExp_pos hN).le
  have h1 : Continuous (fun t : ℝ => |t| ^ critExp N) :=
    continuous_abs.rpow_const (fun _ => Or.inr hp)
  have h2 : Continuous (fun t : ℝ => min (1 : ℝ) (max 0 ((‖x‖ + 1) * (t - 1)))) :=
    continuous_const.min (continuous_const.max (continuous_const.mul (continuous_id.sub continuous_const)))
  exact h1.mul h2

private lemma Ffun_meas_x {N : ℕ} (t : ℝ) : Measurable (fun x : EuclideanSpace ℝ (Fin N) => Ffun N x t) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) => Ffun N x t) := by
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin N) =>
        min (1 : ℝ) (max 0 ((‖x‖ + 1) * (t - 1)))) :=
      continuous_const.min (continuous_const.max ((continuous_norm.add continuous_const).mul continuous_const))
    exact continuous_const.mul h2
  exact hcont.measurable

private lemma Ffun_bound (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    |Ffun N x t| ≤ |t| ^ critExp N := by
  have hm0 : 0 ≤ min (1 : ℝ) (max 0 ((‖x‖ + 1) * (t - 1))) := le_min zero_le_one (le_max_left 0 _)
  have hm1 : min (1 : ℝ) (max 0 ((‖x‖ + 1) * (t - 1))) ≤ 1 := min_le_left _ _
  have hr0 : 0 ≤ |t| ^ critExp N := Real.rpow_nonneg (abs_nonneg t) _
  dsimp [Ffun]
  rw [abs_of_nonneg (mul_nonneg hr0 hm0)]
  exact mul_le_of_le_one_right hr0 hm1

private lemma Ffun_zero {N : ℕ} (hN : 3 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    Ffun N x 0 = 0 := by
  dsimp [Ffun]
  rw [abs_zero, Real.zero_rpow (critExp_pos hN).ne', zero_mul]

private lemma solve_main : ∀ N : ℕ, 3 ≤ N →
    ∃ F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ,
      (∀ x, Continuous (F x)) ∧ (∀ t, Measurable fun x => F x t) ∧
      (∀ x t, |F x t| ≤ |t| ^ (2 * (N : ℝ) / ((N : ℝ) - 2))) ∧
      ∃ u v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k) ∧ HasCompactSupport (u k) ∧
          ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k)) ∧
        (∀ k, Integrable (fun x => F x (u k x)) ∧ Integrable (fun x => F x (v k x))) ∧
        (∃ R : ℝ, ∀ k, ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ≤ R ∧ ∫ x, ‖fderiv ℝ (v k) x‖ ^ 2 ≤ R) ∧
        Tendsto (fun k => ∫ x, ‖fderiv ℝ (fun y => u k y - v k y) x‖ ^ 2) atTop (𝓝 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ k, ε ≤ |(∫ x, F x (u k x)) - ∫ x, F x (v k x)| := by
  intro N hN
  let F := Ffun N
  let u := uFun N hN
  let v := vFun N hN
  have hp_pos := critExp_pos hN
  have hu_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k) := fun k =>
    ((unitBump N).contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
  have hv_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) := fun k =>
    contDiff_const.mul (hu_smooth k)
  have hu_supp : ∀ k, HasCompactSupport (u k) := by
    intro k
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (shiftPt N hN k) 2) ?_
    intro x hx
    by_contra hnx
    exact hx (uFun_zero_outside hN k hnx)
  have hv_supp : ∀ k, HasCompactSupport (v k) := fun k => (hu_supp k).mul_left
  have hu_int : ∀ k, Integrable (fun x => F x (u k x)) := by
    intro k
    have hcont : Continuous (fun x => F x (u k x)) := by
      have h1 : Continuous (fun x => |u k x| ^ critExp N) :=
        (hu_smooth k).continuous.abs.rpow_const (fun _ => Or.inr hp_pos.le)
      have h2 : Continuous (fun x => min (1 : ℝ) (max 0 ((‖x‖ + 1) * (u k x - 1)))) :=
        continuous_const.min (continuous_const.max
          ((continuous_norm.add continuous_const).mul ((hu_smooth k).continuous.sub continuous_const)))
      exact h1.mul h2
    have hsupp : HasCompactSupport (fun x => F x (u k x)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (shiftPt N hN k) 2) ?_
      intro x hx
      by_contra hnx
      apply hx
      change Ffun N x (uFun N hN k x) = 0
      rw [uFun_zero_outside hN k hnx, Ffun_zero hN]
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hv_int : ∀ k, Integrable (fun x => F x (v k x)) := by
    intro k
    have hcont : Continuous (fun x => F x (v k x)) := by
      have h1 : Continuous (fun x => |v k x| ^ critExp N) :=
        (hv_smooth k).continuous.abs.rpow_const (fun _ => Or.inr hp_pos.le)
      have h2 : Continuous (fun x => min (1 : ℝ) (max 0 ((‖x‖ + 1) * (v k x - 1)))) :=
        continuous_const.min (continuous_const.max
          ((continuous_norm.add continuous_const).mul ((hv_smooth k).continuous.sub continuous_const)))
      exact h1.mul h2
    have hsupp : HasCompactSupport (fun x => F x (v k x)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (shiftPt N hN k) 2) ?_
      intro x hx
      by_contra hnx
      apply hx
      change Ffun N x (vFun N hN k x) = 0
      have hv0 : vFun N hN k x = 0 := by
        dsimp [vFun]
        rw [uFun_zero_outside hN k hnx, mul_zero]
      rw [hv0, Ffun_zero hN]
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hfderiv_u : ∀ k x, fderiv ℝ (u k) x = fderiv ℝ (unitBump N : EuclideanSpace ℝ (Fin N) → ℝ) (x - shiftPt N hN k) := by
    intro k x
    have hb_diff : DifferentiableAt ℝ (unitBump N : EuclideanSpace ℝ (Fin N) → ℝ) (x - shiftPt N hN k) :=
      ((unitBump N).contDiff (n := (⊤ : ℕ∞))).differentiable (by decide) (x - shiftPt N hN k)
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => y - shiftPt N hN k)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) x :=
      (hasFDerivAt_id x).sub_const (shiftPt N hN k)
    have hcomp : HasFDerivAt (u k)
        ((fderiv ℝ (unitBump N : EuclideanSpace ℝ (Fin N) → ℝ) (x - shiftPt N hN k)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) x :=
      hb_diff.hasFDerivAt.comp x hsub
    simpa using hcomp.fderiv
  let I₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin N), ‖fderiv ℝ (unitBump N : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ 2
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg (fun _ => sq_nonneg _)
  have hu_grad : ∀ k, ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 = I₀ := by
    intro k
    simp_rw [hfderiv_u k]
    exact integral_sub_right_eq_self
      (fun x : EuclideanSpace ℝ (Fin N) => ‖fderiv ℝ (unitBump N : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ 2)
      (shiftPt N hN k)
  have hfderiv_smul : ∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)),
      ContDiff ℝ (⊤ : ℕ∞) g → fderiv ℝ (fun y => c * g y) x = c • fderiv ℝ g x := by
    intro c g x hg
    exact fderiv_const_smul (hg.differentiable (by decide) x) c
  have hv_grad : ∀ k, ∫ x, ‖fderiv ℝ (v k) x‖ ^ 2 = (1 + 1 / ((k : ℝ) + 1)) ^ 2 * I₀ := by
    intro k
    have heq : ∀ x, ‖fderiv ℝ (v k) x‖ ^ 2 =
        (1 + 1 / ((k : ℝ) + 1)) ^ 2 * ‖fderiv ℝ (u k) x‖ ^ 2 := by
      intro x
      change ‖fderiv ℝ (fun y => (1 + 1 / ((k : ℝ) + 1)) * u k y) x‖ ^ 2 = _
      rw [hfderiv_smul _ (u k) x (hu_smooth k), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [heq]
    rw [integral_const_mul, hu_grad k]
  have huv_grad : ∀ k, ∫ x, ‖fderiv ℝ (fun y => u k y - v k y) x‖ ^ 2 =
      (1 / ((k : ℝ) + 1)) ^ 2 * I₀ := by
    intro k
    have hfun : (fun y => u k y - v k y) = fun y => (-(1 / ((k : ℝ) + 1))) * u k y := by
      ext y
      dsimp [v, vFun, u, uFun]
      ring
    rw [hfun]
    have heq : ∀ x, ‖fderiv ℝ (fun y => (-(1 / ((k : ℝ) + 1))) * u k y) x‖ ^ 2 =
        (1 / ((k : ℝ) + 1)) ^ 2 * ‖fderiv ℝ (u k) x‖ ^ 2 := by
      intro x
      rw [hfderiv_smul _ (u k) x (hu_smooth k), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp_rw [heq]
    rw [integral_const_mul, hu_grad k]
  have hFu_zero : ∀ k, ∫ x, F x (u k x) = 0 := by
    intro k
    have hpt : ∀ x, F x (u k x) = 0 := by
      intro x
      dsimp [F, Ffun, u, uFun]
      have hle : unitBump N (x - shiftPt N hN k) - 1 ≤ 0 := sub_nonpos.mpr (unitBump N).le_one
      have hmul : (‖x‖ + 1) * (unitBump N (x - shiftPt N hN k) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      rw [max_eq_left hmul, min_eq_right zero_le_one, mul_zero]
    simp_rw [hpt]
    exact integral_zero _ _
  let ε : ℝ := ∫ x : EuclideanSpace ℝ (Fin N),
    Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) (fun _ => (1 : ℝ)) x
  have hε_pos : 0 < ε := by
    have hmeas_pos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      Metric.measure_closedBall_pos volume 0 zero_lt_one
    have hmeas_lt : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) < ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).measure_lt_top
    have heq : ε = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal := by
      dsimp [ε]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [heq]
    exact ENNReal.toReal_pos hmeas_pos.ne' hmeas_lt.ne
  refine ⟨F, Ffun_cont_t hN, Ffun_meas_x, Ffun_bound N, u, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨hu_smooth k, hu_supp k, hv_smooth k, hv_supp k⟩
  · intro k
    exact ⟨hu_int k, hv_int k⟩
  · refine ⟨4 * I₀, fun k => ?_⟩
    constructor
    · rw [hu_grad k]
      linarith
    · rw [hv_grad k]
      have hk0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
      have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hsq : (1 + 1 / ((k : ℝ) + 1)) ^ 2 ≤ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq hI₀_nonneg
  · have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2 * I₀) atTop (𝓝 (0 ^ 2 * I₀)) :=
      (hinv.pow 2).mul_const I₀
    rw [zero_pow (by decide), zero_mul] at hlim
    simpa [huv_grad] using hlim
  · refine ⟨ε, hε_pos, fun k => ?_⟩
    rw [hFu_zero k, zero_sub, abs_neg]
    have hFv_nonneg : ∀ x, 0 ≤ F x (v k x) := by
      intro x
      dsimp [F, Ffun]
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (le_min zero_le_one (le_max_left 0 _))
    have hε_eq : ε = ∫ x : EuclideanSpace ℝ (Fin N),
        Set.indicator (Metric.closedBall (shiftPt N hN k) 1) (fun _ => (1 : ℝ)) x := by
      have hind : ∀ x : EuclideanSpace ℝ (Fin N),
          Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) (fun _ => (1 : ℝ))
            (x - shiftPt N hN k) =
          Set.indicator (Metric.closedBall (shiftPt N hN k) 1) (fun _ => (1 : ℝ)) x := by
        intro x
        by_cases hx : x ∈ Metric.closedBall (shiftPt N hN k) 1
        · have hx0 : x - shiftPt N hN k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx]
        · have hnx0 : x - shiftPt N hN k ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          rw [Set.indicator_of_notMem hnx0, Set.indicator_of_notMem hx]
      calc
        ε = ∫ x : EuclideanSpace ℝ (Fin N),
            Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) (fun _ => (1 : ℝ))
              (x - shiftPt N hN k) :=
          (integral_sub_right_eq_self
            (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) (fun _ => (1 : ℝ)))
            (shiftPt N hN k)).symm
        _ = ∫ x : EuclideanSpace ℝ (Fin N),
            Set.indicator (Metric.closedBall (shiftPt N hN k) 1) (fun _ => (1 : ℝ)) x := by
          simp_rw [hind]
    have hmono : ∀ x : EuclideanSpace ℝ (Fin N),
        Set.indicator (Metric.closedBall (shiftPt N hN k) 1) (fun _ => (1 : ℝ)) x ≤ F x (v k x) := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (shiftPt N hN k) 1
      · rw [Set.indicator_of_mem hx]
        have hx0 : x - shiftPt N hN k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        have hu1 : u k x = 1 := (unitBump N).one_of_mem_closedBall hx0
        have hv1 : v k x = 1 + 1 / ((k : ℝ) + 1) := by
          change (1 + 1 / ((k : ℝ) + 1)) * u k x = _
          rw [hu1, mul_one]
        have hnorm_x : (k : ℝ) + 1 ≤ ‖x‖ := by
          have hdist : ‖x - shiftPt N hN k‖ ≤ 1 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          have htri : ‖shiftPt N hN k‖ ≤ ‖x‖ + ‖x - shiftPt N hN k‖ := by
            calc
              ‖shiftPt N hN k‖ = ‖x - (x - shiftPt N hN k)‖ := by congr 1; abel
              _ ≤ ‖x‖ + ‖x - shiftPt N hN k‖ := norm_sub_le _ _
          rw [shiftPt_norm hN k] at htri
          linarith
        have hprod : 1 ≤ (‖x‖ + 1) * (v k x - 1) := by
          rw [hv1]
          have h1 : (k : ℝ) + 1 ≤ ‖x‖ + 1 := by linarith
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          calc
            1 = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp [hkpos.ne']
            _ ≤ (‖x‖ + 1) * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (‖x‖ + 1) * (1 + 1 / ((k : ℝ) + 1) - 1) := by ring
        have hmin1 : min (1 : ℝ) (max 0 ((‖x‖ + 1) * (v k x - 1))) = 1 := by
          rw [max_eq_right (by linarith), min_eq_left hprod]
        have hrpow1 : 1 ≤ |v k x| ^ critExp N := by
          rw [hv1, abs_of_nonneg (by positivity)]
          exact Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]) hp_pos.le
        dsimp [F, Ffun]
        rw [hmin1, mul_one]
        exact hrpow1
      · rw [Set.indicator_of_notMem hx]
        exact hFv_nonneg x
    have hind_int : Integrable (Set.indicator (Metric.closedBall (shiftPt N hN k) 1) (fun _ => (1 : ℝ))) := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_closedBall
      exact integrableOn_const (isCompact_closedBall (shiftPt N hN k) 1).measure_lt_top.ne
    have hle_int : ε ≤ ∫ x, F x (v k x) := by
      rw [hε_eq]
      exact integral_mono hind_int (hv_int k) hmono
    have hnonneg_int : 0 ≤ ∫ x, F x (v k x) := integral_nonneg hFv_nonneg
    rw [abs_of_nonneg hnonneg_int]
    exact hle_int

end OMA.P_mo_206864

theorem OMA.solution : type_of% @OMA.S_mo_206864.main :=
  OMA.P_mo_206864.solve_main
