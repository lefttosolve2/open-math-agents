import OMAStatements.S_mo_395817
import Mathlib

namespace OMA.MO395817

open MeasureTheory Real

/-- The projection of `ℝ^m` to the `(i, j)` coordinate plane, identified with `ℂ`. -/
noncomputable def proj {m : ℕ} (i j : Fin m) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  (x i : ℂ) + (x j : ℂ) * Complex.I

lemma proj_add {m : ℕ} (i j : Fin m) (x y : EuclideanSpace ℝ (Fin m)) :
    proj i j (x + y) = proj i j x + proj i j y := by
  simp [proj]; ring

lemma proj_continuous {m : ℕ} (i j : Fin m) : Continuous (proj i j) := by
  unfold proj
  fun_prop

lemma norm_proj_le {m : ℕ} (i j : Fin m) (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin m)) :
    ‖proj i j x‖ ≤ ‖x‖ := by
  have h1 : ‖proj i j x‖ ^ 2 = (x i) ^ 2 + (x j) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [proj]; ring
  have h2 : (x i) ^ 2 + (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have : ∑ k ∈ ({i, j} : Finset (Fin m)), (x k) ^ 2 ≤ ∑ k, (x k) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    rwa [Finset.sum_pair hij] at this
  rw [← h1] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- Rotation by the angle `θ` in the `(i, j)` coordinate plane, as a function. -/
noncomputable def rotFun {m : ℕ} (i j : Fin m) (θ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k => if k = i then cos θ * x i - sin θ * x j
    else if k = j then sin θ * x i + cos θ * x j else x k)

lemma rotFun_norm {m : ℕ} (i j : Fin m) (hij : i ≠ j) (θ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖rotFun i j θ x‖ = ‖x‖ := by
  have h : ‖rotFun i j θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_add i j hij]
    · simp only [rotFun, if_true, if_neg hij.symm]
      have := sin_sq_add_cos_sq θ
      nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (x i), sq_nonneg (x j)]
    · intro k _ hk
      simp [rotFun, hk.1, hk.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Rotation in the `(i, j)` plane as a linear isometry. -/
noncomputable def rotLI {m : ℕ} (i j : Fin m) (hij : i ≠ j) (θ : ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun := rotFun i j θ
  map_add' x y := by
    ext k
    simp only [rotFun, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    simp only [rotFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  norm_map' x := rotFun_norm i j hij θ x

/-- Rotation in the `(i, j)` plane as a linear isometry equivalence. -/
noncomputable def rot {m : ℕ} (i j : Fin m) (hij : i ≠ j) (θ : ℝ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (rotLI i j hij θ).toLinearIsometryEquiv rfl

lemma proj_rot {m : ℕ} (i j : Fin m) (hij : i ≠ j) (θ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    proj i j (rot i j hij θ x) = proj i j x * Complex.exp (θ * Complex.I) := by
  have h : rot i j hij θ x = rotFun i j θ x := rfl
  rw [h]
  apply Complex.ext
  · simp [proj, rotFun, hij.symm, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  · simp [proj, rotFun, hij.symm, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring

/-- The circle mean of `log max(|z|, ε)` over any circle centred at `p ≠ 0` is at least `log |p|`. -/
lemma lemmaA (p a : ℂ) (hp : p ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    2 * π * Real.log ‖p‖ ≤
      ∫ θ in (0:ℝ)..2 * π, Real.log (max ‖p + a * Complex.exp (θ * Complex.I)‖ ε) := by
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hcont : Continuous (fun θ : ℝ => Real.log (max ‖p + a * Complex.exp (θ * Complex.I)‖ ε)) := by
    refine Continuous.log (by fun_prop) (fun θ => ?_)
    exact (lt_of_lt_of_le hε (le_max_right _ _)).ne'
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have : Real.log ‖p‖ ≤ Real.log (max ‖p‖ ε) := Real.log_le_log hpn (le_max_left _ _)
    have h2 : (0:ℝ) < 2 * π := by positivity
    nlinarith
  · have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
    set R : ℝ := ‖a‖ / ε with hR
    have hRpos : 0 < R := div_pos han hε
    set a' : ℂ := -((R : ℂ) * (p / a)) with ha'
    have key := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := a') (c := 0)
      hRpos.ne'
    have hint : IntervalIntegrable (fun θ => Real.log ‖circleMap 0 R θ - a'‖) volume 0 (2 * π) :=
      circleIntegrable_log_norm_sub_const (a := a') (c := 0) R
    have hnorm : ∀ θ : ℝ, ‖circleMap 0 R θ - a'‖ = ‖p + a * Complex.exp (θ * Complex.I)‖ / ε := by
      intro θ
      have h1 : circleMap 0 R θ - a' =
          ((R : ℂ) / a) * (p + a * Complex.exp (θ * Complex.I)) := by
        simp only [circleMap, ha', zero_add]
        field_simp
        ring
      rw [h1, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos, hR]
      field_simp
    have hpt : ∀ θ : ℝ, Real.log ε + Real.log ‖circleMap 0 R θ - a'‖ ≤
        Real.log (max ‖p + a * Complex.exp (θ * Complex.I)‖ ε) := by
      intro θ
      rw [hnorm θ]
      set s : ℝ := ‖p + a * Complex.exp (θ * Complex.I)‖ with hs
      have hs0 : 0 ≤ s := norm_nonneg _
      rcases hs0.eq_or_lt with h0 | h0
      · rw [← h0]; simp [max_eq_right hε.le]
      · rw [Real.log_div h0.ne' hε.ne']
        have : Real.log s ≤ Real.log (max s ε) := Real.log_le_log h0 (le_max_left _ _)
        linarith
    have hmono : ∫ θ in (0:ℝ)..2 * π, (Real.log ε + Real.log ‖circleMap 0 R θ - a'‖) ≤
        ∫ θ in (0:ℝ)..2 * π, Real.log (max ‖p + a * Complex.exp (θ * Complex.I)‖ ε) := by
      apply intervalIntegral.integral_mono_on (by positivity)
      · exact (intervalIntegrable_const).add hint
      · exact hcont.intervalIntegrable _ _
      · intro θ _; exact hpt θ
    have hsplit : ∫ θ in (0:ℝ)..2 * π, (Real.log ε + Real.log ‖circleMap 0 R θ - a'‖) =
        2 * π * Real.log ε + 2 * π * circleAverage (fun z => Real.log ‖z - a'‖) 0 R := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hint]
      rw [circleAverage_def]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have h2 : (2 * π) ≠ 0 := by positivity
      field_simp
    have hval : Real.log R + Real.log (‖p‖ / ‖a‖) ≤
        circleAverage (fun z => Real.log ‖z - a'‖) 0 R := by
      rw [key]
      have hq : R⁻¹ * ‖(0:ℂ) - a'‖ = ‖p‖ / ‖a‖ := by
        rw [ha']
        simp only [zero_sub, neg_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hRpos]
        field_simp
      rw [hq, Real.posLog_def]
      simp only [add_le_add_iff_left]
      exact le_max_right _ _
    have hlog : Real.log ε + (Real.log R + Real.log (‖p‖ / ‖a‖)) = Real.log ‖p‖ := by
      rw [hR, Real.log_div han.ne' hε.ne', Real.log_div hpn.ne' han.ne']
      ring
    have h2 : (0:ℝ) < 2 * π := by positivity
    calc 2 * π * Real.log ‖p‖ = 2 * π * (Real.log ε + (Real.log R + Real.log (‖p‖ / ‖a‖))) := by
          rw [hlog]
      _ ≤ 2 * π * Real.log ε + 2 * π * circleAverage (fun z => Real.log ‖z - a'‖) 0 R := by
          nlinarith
      _ = _ := hsplit.symm
      _ ≤ _ := hmono

/-- `G ε z = log max(|z|, ε)`. -/
noncomputable def G (ε : ℝ) (z : ℂ) : ℝ := Real.log (max ‖z‖ ε)

lemma G_continuous (ε : ℝ) (hε : 0 < ε) : Continuous (G ε) := by
  unfold G
  refine Continuous.log (by fun_prop) (fun z => ?_)
  exact (lt_of_lt_of_le hε (le_max_right _ _)).ne'

lemma key {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : EuclideanSpace ℝ (Fin m))
    (hc : proj i j c ≠ 0) (r : ℝ) (ε : ℝ) (hε : 0 < ε) :
    Real.log ‖proj i j c‖ * (volume.real (Metric.ball c r)) ≤
      ∫ y in Metric.ball c r, G ε (proj i j y) := by
  set B : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 r with hB
  set p : ℂ := proj i j c with hp
  set J : ℝ := ∫ y in B, G ε (p + proj i j y) with hJ
  have hGc := G_continuous ε hε
  have hprc := proj_continuous i j
  -- (a) translation
  have ha : ∫ y in Metric.ball c r, G ε (proj i j y) = J := by
    rw [hJ, ← integral_indicator measurableSet_ball,
      ← integral_indicator measurableSet_ball]
    rw [← integral_add_left_eq_self _ c]
    congr 1
    ext x
    simp only [Set.indicator, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero,
      proj_add, hp]
  -- (b) rotation
  have hb : ∀ θ : ℝ, ∫ y in B, G ε (p + proj i j y * Complex.exp (θ * Complex.I)) = J := by
    intro θ
    have h1 := (rot i j hij θ).measurePreserving.setIntegral_preimage_emb
      (rot i j hij θ).toHomeomorph.measurableEmbedding (fun y => G ε (p + proj i j y)) B
    have h2 : (rot i j hij θ) ⁻¹' B = B := by
      ext y
      simp [hB]
    rw [h2] at h1
    rw [hJ, ← h1]
    congr 1
    ext y
    rw [proj_rot]
  -- integrability on the product
  have hFc : Continuous (fun q : EuclideanSpace ℝ (Fin m) × ℝ =>
      G ε (p + proj i j q.1 * Complex.exp (q.2 * Complex.I))) := by
    apply hGc.comp
    have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin m) × ℝ => proj i j q.1) :=
      hprc.comp continuous_fst
    exact continuous_const.add (h1.mul (by fun_prop))
  have hFi : Integrable (fun q : EuclideanSpace ℝ (Fin m) × ℝ =>
      G ε (p + proj i j q.1 * Complex.exp (q.2 * Complex.I)))
      ((volume.restrict B).prod (volume.restrict (Set.Ioc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r ×ˢ
        Set.Icc (0:ℝ) (2 * π)) := (isCompact_closedBall _ _).prod isCompact_Icc
    have := hFc.continuousOn.integrableOn_compact (μ := volume) hcomp
    exact this.mono_set (Set.prod_mono Metric.ball_subset_closedBall Set.Ioc_subset_Icc_self)
  have h2pi : (0:ℝ) ≤ 2 * π := by positivity
  -- (c) Fubini
  have hc1 : 2 * π * J = ∫ θ in (0:ℝ)..2 * π,
      ∫ y in B, G ε (p + proj i j y * Complex.exp (θ * Complex.I)) := by
    simp only [hb, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hc2 : (∫ θ in (0:ℝ)..2 * π,
      ∫ y in B, G ε (p + proj i j y * Complex.exp (θ * Complex.I))) =
      ∫ y in B, ∫ θ in (0:ℝ)..2 * π, G ε (p + proj i j y * Complex.exp (θ * Complex.I)) := by
    rw [intervalIntegral.integral_of_le h2pi]
    simp only [intervalIntegral.integral_of_le h2pi]
    exact (integral_integral_swap (f := fun (y : EuclideanSpace ℝ (Fin m)) (θ : ℝ) =>
      G ε (p + proj i j y * Complex.exp (θ * Complex.I))) hFi).symm
  -- (d) pointwise lower bound and conclusion
  have hd : ∀ y : EuclideanSpace ℝ (Fin m), 2 * π * Real.log ‖p‖ ≤
      ∫ θ in (0:ℝ)..2 * π, G ε (p + proj i j y * Complex.exp (θ * Complex.I)) :=
    fun y => lemmaA p (proj i j y) hc ε hε
  have hinner : IntegrableOn (fun y : EuclideanSpace ℝ (Fin m) =>
      ∫ θ in (0:ℝ)..2 * π, G ε (p + proj i j y * Complex.exp (θ * Complex.I))) B := by
    have := hFi.integral_prod_left
    simp only [intervalIntegral.integral_of_le h2pi]
    exact this
  have hfin : volume B ≠ ⊤ := (Metric.isBounded_ball.measure_lt_top).ne
  have he : (2 * π * Real.log ‖p‖) * volume.real B ≤
      ∫ y in B, ∫ θ in (0:ℝ)..2 * π, G ε (p + proj i j y * Complex.exp (θ * Complex.I)) := by
    have hconst : ∫ _y in B, (2 * π * Real.log ‖p‖) = (2 * π * Real.log ‖p‖) * volume.real B := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    apply setIntegral_mono_on
    · exact integrableOn_const hfin
    · exact hinner
    · exact measurableSet_ball
    · intro y _; exact hd y
  have hvol : volume.real (Metric.ball c r) = volume.real B := by
    simp only [Measure.real, hB, Measure.addHaar_ball_center]
  rw [ha, hvol]
  have h2 : (0:ℝ) < 2 * π := by positivity
  have : 2 * π * (Real.log ‖p‖ * volume.real B) ≤ 2 * π * J := by
    rw [hc1, hc2]; linarith
  exact le_of_mul_le_mul_left this h2

/-- The function `-log |(x_i, x_j)|`, with value `+∞` where `(x_i, x_j) = 0`. -/
noncomputable def uFun {m : ℕ} (i j : Fin m) (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  if proj i j x = 0 then ⊤ else ((-Real.log ‖proj i j x‖ : ℝ) : EReal)

lemma trunc_eq {m : ℕ} (i j : Fin m) (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (min (uFun i j y) (t : EReal)).toReal = -G (Real.exp (-t)) (proj i j y) := by
  unfold uFun G
  by_cases h : proj i j y = 0
  · simp [h, max_eq_right (Real.exp_pos (-t)).le]
  · rw [if_neg h, ← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe]
    have hn : 0 < ‖proj i j y‖ := norm_pos_iff.mpr h
    rcases le_total ‖proj i j y‖ (Real.exp (-t)) with h1 | h1
    · rw [max_eq_right h1, Real.log_exp]
      have : Real.log ‖proj i j y‖ ≤ -t := by
        have := Real.log_le_log hn h1
        rwa [Real.log_exp] at this
      rw [min_eq_right (by linarith)]
      ring
    · rw [max_eq_left h1]
      have : -t ≤ Real.log ‖proj i j y‖ := by
        have := Real.log_le_log (Real.exp_pos (-t)) h1
        rwa [Real.log_exp] at this
      rw [min_eq_left (by linarith)]

lemma uFun_ne_bot {m : ℕ} (i j : Fin m) (x : EuclideanSpace ℝ (Fin m)) : uFun i j x ≠ ⊥ := by
  unfold uFun
  split_ifs
  · simp
  · exact EReal.coe_ne_bot _

lemma trunc_le {m : ℕ} (i j : Fin m) (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ((-G (Real.exp (-t)) (proj i j y) : ℝ) : EReal) ≤ uFun i j y := by
  rw [← trunc_eq]
  have h1 : min (uFun i j y) (t : EReal) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (EReal.coe_lt_top t))
  have h2 : min (uFun i j y) (t : EReal) ≠ ⊥ := by
    intro h
    rcases min_eq_iff.mp h with h | h
    · exact uFun_ne_bot i j y h.1
    · exact EReal.coe_ne_bot t h.1
  rw [EReal.coe_toReal h1 h2]
  exact min_le_left _ _

lemma uFun_lsc {m : ℕ} (i j : Fin m) : LowerSemicontinuous (uFun i j) := by
  intro x a ha
  obtain ⟨s, has, hsu⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin m) =>
      -G (Real.exp (-(s + 1))) (proj i j y)) :=
    ((G_continuous _ (Real.exp_pos _)).comp (proj_continuous i j)).neg
  have hx : s < -G (Real.exp (-(s + 1))) (proj i j x) := by
    rw [← trunc_eq]
    have h1 : (s : EReal) < min (uFun i j x) ((s + 1 : ℝ) : EReal) :=
      lt_min hsu (by exact_mod_cast lt_add_one s)
    have h2 : min (uFun i j x) ((s + 1 : ℝ) : EReal) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (EReal.coe_lt_top _))
    have h3 : min (uFun i j x) ((s + 1 : ℝ) : EReal) ≠ ⊥ := ne_bot_of_gt h1
    rw [← EReal.coe_toReal h2 h3] at h1
    exact_mod_cast h1
  have hev := hcont.continuousAt.eventually (lt_mem_nhds hx)
  filter_upwards [hev] with y hy
  calc a < (s : EReal) := has
    _ < ((-G (Real.exp (-(s + 1))) (proj i j y) : ℝ) : EReal) := by exact_mod_cast hy
    _ ≤ uFun i j y := trunc_le i j _ y

end OMA.MO395817

theorem OMA.solution : type_of% @OMA.S_mo_395817.main := by
  intro m hm
  let E := EuclideanSpace ℝ (Fin m)
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let L : Set (EuclideanSpace ℝ (Fin m)) := {x | OMA.MO395817.proj i j x = 0}
  have hLc : IsClosed L := isClosed_eq (OMA.MO395817.proj_continuous i j) continuous_const
  have hUo : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 \ L) :=
    Metric.isOpen_ball.sdiff hLc
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_proj : ∀ δ : ℝ, OMA.MO395817.proj i j (δ • e) = (δ : ℂ) := by
    intro δ
    simp [OMA.MO395817.proj, e, hij.symm]
  have h0L : (0 : EuclideanSpace ℝ (Fin m)) ∈ L := by
    simp [L, OMA.MO395817.proj]
  refine ⟨Metric.ball 0 1 \ L, hUo, Metric.isBounded_ball.subset Set.sdiff_subset,
    L ∩ Metric.ball 0 1, ⟨0, h0L, by simp⟩, ⟨Metric.ball 0 1, Metric.isOpen_ball, ?_⟩, ?_⟩
  · -- `E` is the part of the frontier inside the open unit ball
    ext x
    constructor
    · rintro ⟨hxL, hxB⟩
      refine ⟨hxB, ?_, ?_⟩
      · rw [Metric.mem_closure_iff]
        intro ε hε
        have hx1 : ‖x‖ < 1 := by simpa using hxB
        set δ : ℝ := min ε (1 - ‖x‖) / 2 with hδ
        have hδpos : 0 < δ := by
          have : 0 < min ε (1 - ‖x‖) := lt_min hε (by linarith)
          positivity
        have hδ1 : δ < ε := by
          have : min ε (1 - ‖x‖) ≤ ε := min_le_left _ _
          linarith
        have hδ2 : δ < 1 - ‖x‖ := by
          have : min ε (1 - ‖x‖) ≤ 1 - ‖x‖ := min_le_right _ _
          linarith
        have hnorm : ‖δ • e‖ = δ := by
          rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos hδpos]
        refine ⟨x + δ • e, ⟨?_, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          calc ‖x + δ • e‖ ≤ ‖x‖ + ‖δ • e‖ := norm_add_le _ _
            _ = ‖x‖ + δ := by rw [hnorm]
            _ < 1 := by linarith
        · intro hmem
          have h1 : OMA.MO395817.proj i j (x + δ • e) = 0 := hmem
          rw [OMA.MO395817.proj_add, he_proj] at h1
          have h2 : OMA.MO395817.proj i j x = 0 := hxL
          rw [h2, zero_add] at h1
          exact hδpos.ne' (by exact_mod_cast h1)
        · rw [dist_eq_norm]
          have : x - (x + δ • e) = -(δ • e) := by abel
          rw [this, norm_neg, hnorm]
          exact hδ1
      · intro hint
        exact (interior_subset hint).2 hxL
    · rintro ⟨hxB, hxf⟩
      refine ⟨?_, hxB⟩
      by_contra hxL
      have : x ∈ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 \ L) := by
        rw [hUo.interior_eq]
        exact ⟨hxB, hxL⟩
      exact hxf.2 this
  · -- polarity
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, OMA.MO395817.uFun i j,
      ⟨(OMA.MO395817.uFun_lsc i j).lowerSemicontinuousOn _, fun x _ =>
        OMA.MO395817.uFun_ne_bot i j x, ?_, ?_⟩, ?_⟩
    · intro x _
      refine ⟨e, ?_, ?_⟩
      · rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
        exact Set.mem_univ _
      · have h1 : OMA.MO395817.proj i j e = 1 := by
          have := he_proj 1
          simpa using this
        simp [OMA.MO395817.uFun, h1]
    · intro x r hr _ t
      have hfun : (fun y => (min (OMA.MO395817.uFun i j y) (t : EReal)).toReal) =
          fun y => -OMA.MO395817.G (Real.exp (-t)) (OMA.MO395817.proj i j y) := by
        funext y
        exact OMA.MO395817.trunc_eq i j t y
      rw [hfun]
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin m) =>
          -OMA.MO395817.G (Real.exp (-t)) (OMA.MO395817.proj i j y)) :=
        ((OMA.MO395817.G_continuous _ (Real.exp_pos _)).comp
          (OMA.MO395817.proj_continuous i j)).neg
      constructor
      · exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
          Metric.ball_subset_closedBall
      · by_cases hx : OMA.MO395817.proj i j x = 0
        · simp [OMA.MO395817.uFun, hx]
        · have hk := OMA.MO395817.key i j hij x hx r (Real.exp (-t)) (Real.exp_pos _)
          have hu : OMA.MO395817.uFun i j x =
              ((-Real.log ‖OMA.MO395817.proj i j x‖ : ℝ) : EReal) := by
            simp [OMA.MO395817.uFun, hx]
          rw [hu, EReal.coe_le_coe_iff, MeasureTheory.setAverage_eq, MeasureTheory.integral_neg,
            smul_eq_mul]
          have hpos : 0 < MeasureTheory.volume.real (Metric.ball x r) := by
            have h1 : 0 < MeasureTheory.volume (Metric.ball x r) := Metric.measure_ball_pos _ x hr
            have h2 : MeasureTheory.volume (Metric.ball x r) ≠ ⊤ :=
              (Metric.isBounded_ball.measure_lt_top).ne
            exact ENNReal.toReal_pos h1.ne' h2
          rw [mul_neg, neg_le_neg_iff, ← div_eq_inv_mul, le_div_iff₀ hpos]
          exact hk
    · rintro x ⟨hxL, _⟩
      have h2 : OMA.MO395817.proj i j x = 0 := hxL
      simp [OMA.MO395817.uFun, h2]
