import OMAStatements.S_mo_206864

namespace OMA.X_mo_206864

open MeasureTheory Filter Topology Metric

def bmp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) : ContDiffBump c :=
  ⟨1, 2, one_pos, one_lt_two⟩

lemma bmp_tr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c x : E) :
    bmp c x = bmp (0 : E) (x - c) := by
  rw [ContDiffBump.apply, ContDiffBump.apply, sub_zero]
  rfl

theorem X_main : ∀ N : ℕ, 3 ≤ N →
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
  set p : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2) with hpdef
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < p := by
    rw [hpdef]
    apply div_pos <;> linarith
  let F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t =>
    |t| ^ p * min 1 (max 0 ((‖x‖ + 1) * (t - 1)))
  have hFnn : ∀ x t, 0 ≤ F x t := fun x t =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg t) p) (le_min zero_le_one (le_max_left _ _))
  have hcF : ∀ x, Continuous (F x) := by
    intro x
    exact (continuous_abs.rpow_const (fun _ => Or.inr hp.le)).mul
      (continuous_const.min (continuous_const.max
        (continuous_const.mul (continuous_id.sub continuous_const))))
  have hFcont2 : ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g →
      Continuous (fun x => F x (g x)) := by
    intro g hg
    exact ((continuous_abs.comp hg).rpow_const (fun _ => Or.inr hp.le)).mul
      (continuous_const.min (continuous_const.max
        ((continuous_norm.add continuous_const).mul (hg.sub continuous_const))))
  refine ⟨F, hcF, fun t => (hFcont2 (fun _ => t) continuous_const).measurable, ?_, ?_⟩
  · intro x t
    rw [abs_of_nonneg (hFnn x t)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg t) p) (min_le_left _ _)
  let i0 : Fin N := ⟨0, by omega⟩
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i0 1
  have he : ‖e‖ = 1 := by simp [e]
  let c : ℕ → EuclideanSpace ℝ (Fin N) := fun k => ((k : ℝ) + 3) • e
  have hc : ∀ k, ‖c k‖ = (k : ℝ) + 3 := by
    intro k
    simp only [c, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  let a : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  let u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => bmp (c k) x
  let v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => a k * u k x
  set I0 : ℝ := ∫ x, ‖fderiv ℝ (bmp (0 : EuclideanSpace ℝ (Fin N))) x‖ ^ 2 with hI0
  have hI0nn : 0 ≤ I0 := integral_nonneg (fun x => by positivity)
  have hud : ∀ k, Differentiable ℝ (u k) := fun k =>
    ((bmp (c k)).contDiff (n := 1)).differentiable (by norm_num)
  have hfd_u : ∀ k x, fderiv ℝ (u k) x = fderiv ℝ (bmp (0 : EuclideanSpace ℝ (Fin N))) (x - c k) := by
    intro k x
    have : u k = fun y => bmp (0 : EuclideanSpace ℝ (Fin N)) (y - c k) := by
      funext y
      exact bmp_tr (c k) y
    rw [this]
    exact fderiv_comp_sub (c k)
  have hI_u : ∀ k, ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 = I0 := by
    intro k
    simp_rw [hfd_u]
    exact integral_sub_right_eq_self (fun y => ‖fderiv ℝ (bmp (0 : EuclideanSpace ℝ (Fin N))) y‖ ^ 2) (c k)
  have hI_smul : ∀ k (b : ℝ), ∫ x, ‖fderiv ℝ (fun y => b * u k y) x‖ ^ 2 = b ^ 2 * I0 := by
    intro k b
    have h1 : ∀ x, fderiv ℝ (fun y => b * u k y) x = b • fderiv ℝ (u k) x :=
      fun x => fderiv_const_mul (hud k x) b
    simp_rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul, hI_u]
  have ha1 : ∀ k, 1 ≤ a k := fun k => by
    simp only [a]
    have : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have ha2 : ∀ k, a k ≤ 2 := fun k => by
    simp only [a]
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    linarith
  have hFu : ∀ k x, F x (u k x) = 0 := by
    intro k x
    have h1 : u k x ≤ 1 := (bmp (c k)).le_one
    have h2 : (‖x‖ + 1) * (u k x - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    simp only [F, max_eq_left h2, min_eq_right zero_le_one, mul_zero]
  have hvcont : ∀ k, Continuous (v k) := fun k =>
    continuous_const.mul (bmp (c k)).continuous
  have hvcs : ∀ k, HasCompactSupport (v k) := fun k =>
    (bmp (c k)).hasCompactSupport.mul_left
  have hFv_int : ∀ k, Integrable (fun x => F x (v k x)) := by
    intro k
    apply (hFcont2 _ (hvcont k)).integrable_of_hasCompactSupport
    apply (hvcs k).mono
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp only [F, h0, abs_zero, Real.zero_rpow hp.ne', zero_mul]
  refine ⟨u, v, fun k => ⟨(bmp (c k)).contDiff, (bmp (c k)).hasCompactSupport,
    contDiff_const.mul (bmp (c k)).contDiff, hvcs k⟩, fun k => ⟨?_, hFv_int k⟩, ?_, ?_, ?_⟩
  · simp_rw [hFu]
    exact integrable_zero _ _ _
  · refine ⟨4 * I0, fun k => ⟨?_, ?_⟩⟩
    · rw [hI_u]
      linarith
    · show ∫ x, ‖fderiv ℝ (fun y => a k * u k y) x‖ ^ 2 ≤ 4 * I0
      rw [hI_smul]
      have : a k ^ 2 ≤ 4 := by nlinarith [ha1 k, ha2 k]
      nlinarith
  · have h1 : ∀ k, (fun y => u k y - v k y) = fun y => (-(1 / ((k : ℝ) + 1))) * u k y := by
      intro k
      funext y
      simp only [v, a]
      ring
    simp_rw [h1, hI_smul]
    have h2 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 := ((h2.neg.pow 2).mul_const I0)
    simpa using h3
  · refine ⟨volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1), ?_, fun k => ?_⟩
    · exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    · simp_rw [hFu, integral_zero, zero_sub, abs_neg]
      rw [abs_of_nonneg (integral_nonneg (fun x => hFnn x _))]
      have hball : volume.real (ball (c k) 1) =
          volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
        simp only [Measure.real, Measure.addHaar_ball_center]
      rw [← hball]
      have hind : ∫ x, (ball (c k) 1).indicator (fun _ => (1 : ℝ)) x =
          volume.real (ball (c k) 1) := by
        rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one]
      rw [← hind]
      apply integral_mono ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)) (hFv_int k)
      intro x
      by_cases hx : x ∈ ball (c k) 1
      · rw [Set.indicator_of_mem hx]
        have hu1 : u k x = 1 := by
          apply (bmp (c k)).one_of_mem_closedBall
          show x ∈ closedBall (c k) 1
          exact Metric.ball_subset_closedBall hx
        have hv : v k x = a k := by simp only [v, hu1, mul_one]
        have hxn : (k : ℝ) + 2 ≤ ‖x‖ := by
          have h1 : dist x (c k) < 1 := hx
          have h2 := norm_sub_norm_le (c k) x
          rw [hc] at h2
          rw [dist_eq_norm, ← norm_neg, neg_sub] at h1
          linarith
        have hm : 1 ≤ (‖x‖ + 1) * (a k - 1) := by
          simp only [a]
          rw [add_sub_cancel_left, mul_one_div, le_div_iff₀ (by positivity)]
          linarith
        show 1 ≤ |v k x| ^ p * min 1 (max 0 ((‖x‖ + 1) * (v k x - 1)))
        rw [hv, min_eq_left (le_max_of_le_right hm), mul_one]
        exact Real.one_le_rpow (by rw [abs_of_pos (by linarith [ha1 k])]; exact ha1 k) hp.le
      · rw [Set.indicator_of_notMem hx]
        exact hFnn _ _

end OMA.X_mo_206864

theorem OMA.solution : type_of% @OMA.S_mo_206864.main := OMA.X_mo_206864.X_main
