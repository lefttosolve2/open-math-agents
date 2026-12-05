import OMAStatements.S_mo_401892
import Mathlib
open OMA.S_mo_401892 MeasureTheory Metric Set
open scoped ContDiff
noncomputable section
private def b : ContDiffBump (0 : E) := ⟨1/2, 3/4, by norm_num, by norm_num⟩
private def u (t : ℝ) (x : E) : ℝ := 1 + t^10 * b ((t^3) • x)
private lemma smooth (t : ℝ) : ContDiff ℝ ∞ (u t) := by
  unfold u
  have hb : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  have hl : ContDiff ℝ ∞ (fun x : E => t^3 • x) := by
    fun_prop
  exact contDiff_const.add (contDiff_const.mul (hb.comp hl))
private lemma vol (r : ℝ) (hr : 0 ≤ r) : volume.real (ball (0 : E) r) = r^13 * volume.real D := by
  unfold Measure.real
  rw [Measure.addHaar_ball volume _ hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [D]
private lemma integ {f : E → ℝ} (hf : Continuous f) : IntegrableOn f D :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set ball_subset_closedBall
private lemma outside (t : ℝ) (x : E) (hx : 1 ≤ ‖t^3 • x‖) : u t x = 1 := by
  have h := b.zero_of_le_dist (x := t^3 • x) (by rw [dist_zero_right]; change 3/4 ≤ _; linarith)
  simp [u,h]
private lemma deriv_bound (t : ℝ) (x : E) (ht : 1 ≤ t) (K : ℝ) (hK : ∀ y, ‖fderiv ℝ (b : E → ℝ) y‖ ≤ K) :
    ‖fderiv ℝ (u t) x‖ ≤ t^13 * K := by
  let L := t^3 • ContinuousLinearMap.id ℝ E
  have hd := (((b.contDiff (n := ⊤)).differentiable (by simp)).differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).const_smul (t^10)
  have he : HasFDerivAt (u t) ((t^10) • ((fderiv ℝ (b : E → ℝ) (L x)).comp L)) x := hd.const_add 1
  rw [he.fderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ t^10 * (‖fderiv ℝ (b : E → ℝ) (L x)‖ * ‖L‖) := by gcongr; apply ContinuousLinearMap.opNorm_comp_le
    _ ≤ t^10 * (K * t^3) := by
      have hnorm : ‖L‖ = t^3 := by rw [show L = t^3 • ContinuousLinearMap.id ℝ E from rfl,norm_smul, ContinuousLinearMap.norm_id,Real.norm_eq_abs, abs_of_nonneg (by positivity),mul_one]
      rw [hnorm]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK _) (by positivity)) (by positivity)
    _ = _ := by ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401892.main) := by
  intro est
  have cb : Continuous (fderiv ℝ (b : E → ℝ)) := (b.contDiff (n := ⊤)).continuous_fderiv (by simp)
  obtain ⟨K,hK⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous cb
  have k0 : 0 ≤ K := (norm_nonneg _).trans (hK (0 : E))
  let V := volume.real D
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume (0:E) zero_lt_one).ne' measure_ball_lt_top.ne
  obtain ⟨B, hB⟩ := est ((10 + K^3)*V) (by positivity)
  let t := max 2 ((B+1)*2^13/V)
  have ht : 2 ≤ t := le_max_left ..
  have ht0 : 0 < t := by linarith
  let r := (t^3)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; apply inv_lt_one_of_one_lt₀; nlinarith [sq_nonneg t, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ht 3]
  let S := ball (0 : E) r
  let T := ball (0 : E) (r/2)
  have subS : S ⊆ D := ball_subset_ball hr1.le
  have subT : T ⊆ D := ball_subset_ball (by linarith)
  have scale (x : E) : ‖t^3 • x‖ = t^3 * ‖x‖ := by simp [norm_smul, abs_of_pos ht0]
  have out (x : E) (hx : r ≤ ‖x‖) : u t x = 1 := by
    apply outside; rw [scale]; calc
      (1:ℝ) = t^3 * r := by dsimp [r]; field_simp
      _ ≤ _ := by gcongr
  have bd := hB (u t) (smooth t) (by intro x hx; apply out; simpa [mem_sphere, dist_zero_right] using hr1.le.trans_eq ((mem_sphere.mp hx).symm.trans (dist_zero_right x)))
  let F := fun x : E => |u t x|^3 + ‖fderiv ℝ (u t) x‖^3
  have iF : IntegrableOn F D := integ (((smooth t).continuous.abs.pow 3).add (((smooth t).continuous_fderiv (by simp)).norm.pow 3))
  let M := (8+K^3)*t^39
  have m0 : 0 ≤ M := by dsimp [M]; positivity
  have ic (a : ℝ) : IntegrableOn (fun _ : E => a) D := integ continuous_const
  have iM := (ic M).indicator (show MeasurableSet S from measurableSet_ball)
  have iT := (ic (t^40)).indicator (show MeasurableSet T from measurableSet_ball)
  have e : energy (u t) ≤ (10+K^3)*V := by
    calc
      energy (u t) ≤ ∫ x in D, ((1:ℝ) + S.indicator (fun _ => M) x) := by
        apply setIntegral_mono_on iF ((ic 1).add iM) measurableSet_ball
        intro x hx
        change F x ≤ 1 + S.indicator (fun _ => M) x
        by_cases hs : x ∈ S
        · rw [indicator_of_mem hs]
          have bv : 0 ≤ b (t^3 • x) ∧ b (t^3 • x) ≤ 1 := ⟨b.nonneg,b.le_one⟩
          have hu : |u t x| ≤ 2*t^13 := by
            rw [u, abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg (by positivity) bv.1))]
            have a : t^10 ≤ t^13 := pow_le_pow_right₀ (by linarith) (by decide)
            nlinarith [mul_le_mul_of_nonneg_left bv.2 (show 0 ≤ t^10 by positivity), one_le_pow₀ (show 1 ≤ t by linarith) (n := 13)]
          have d := deriv_bound t x (by linarith) K hK
          dsimp [M,F]; nlinarith [pow_le_pow_left₀ (abs_nonneg _) hu 3, pow_le_pow_left₀ (norm_nonneg _) d 3]
        · rw [indicator_of_notMem hs]; simp only [add_zero]
          have hn : r ≤ ‖x‖ := by simpa [S, mem_ball, dist_zero_right] using hs
          have hh : 3/4 < t^3 * ‖x‖ := calc
            (3/4:ℝ) < 1 := by norm_num
            _ = t^3*r := by dsimp [r]; field_simp
            _ ≤ _ := by gcongr
          have hc : Continuous (fun y : E => t^3 * ‖y‖) := by fun_prop
          have he : u t =ᶠ[nhds x] (fun _ => (1:ℝ)) := by
            filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hh] with y hy
            have hz := b.zero_of_le_dist (x := t^3 • y) (by rw [dist_zero_right,scale]; exact hy.le)
            simp [u,hz]
          simp [F,out x hn,he.fderiv_eq]
      _ = V + volume.real S * M := by rw [integral_add (ic 1) iM, setIntegral_indicator measurableSet_ball, inter_eq_right.mpr subS]; simp [V,smul_eq_mul]
      _ ≤ _ := by rw [show volume.real S = r^13*V from vol r hr.le]; dsimp [M,r]; field_simp; nlinarith
  have low : volume.real T * t^40 ≤ fourth (u t) := by
    calc
      _ = ∫ x in D, T.indicator (fun _ => t^40) x := by rw [setIntegral_indicator measurableSet_ball, inter_eq_right.mpr subT]; simp [smul_eq_mul]
      _ ≤ _ := by
        apply setIntegral_mono_on iT (integ ((smooth t).continuous.abs.pow 4)) measurableSet_ball
        intro x hx
        by_cases h : x ∈ T
        · rw [indicator_of_mem h]; have hn : ‖x‖ < r/2 := by simpa [T,mem_ball,dist_zero_right] using h
          have bh : b (t^3 • x) = 1 := b.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, scale]; change _ ≤ 1/2; dsimp [r] at hn; field_simp at hn; linarith)
          simp [u,bh,abs_of_nonneg (show 0 ≤ 1+t^10 by positivity)]; nlinarith [pow_le_pow_left₀ (show 0 ≤ t^10 by positivity) (show t^10 ≤ 1+t^10 by linarith) 4]
        · rw [indicator_of_notMem h]; exact pow_nonneg (abs_nonneg _) 4
  rw [show volume.real T = (r/2)^13*V from vol _ (by positivity)] at low
  have hh := low.trans (bd e)
  have eqn : (r/2)^13*V*t^40 = t*V/2^13 := by dsimp [r]; field_simp <;> ring
  rw [eqn] at hh
  have hmax : (B+1)*2^13/V ≤ t := le_max_right ..
  have := (div_le_iff₀ hv).mp hmax
  linarith
