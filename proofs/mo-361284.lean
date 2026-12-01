import OMAStatements.S_mo_361284
import Mathlib

namespace Mo361284Aux

open MeasureTheory Set Filter Topology

lemma uIcc_sub {a b c d : ℝ} (h1 : c ≤ a) (h2 : a ≤ b) (h3 : b ≤ d) :
    uIcc a b ⊆ uIcc c d := by
  rw [uIcc_of_le h2, uIcc_of_le (le_trans (le_trans h1 h2) h3)]
  exact Icc_subset_Icc h1 h3

/-- Concavity of `a ↦ a^α` for `α ∈ (0, 1)`: `a^α ≤ b^α + α * b^(α - 1) * (a - b)`. -/
lemma rpow_le_tangent {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hb : 0 < b) :
    a ^ α ≤ b ^ α + α * b ^ (α - 1) * (a - b) := by
  have h1 : (a / b) ^ α * (1 : ℝ) ^ (1 - α) ≤ α * (a / b) + (1 - α) * 1 :=
    Real.geom_mean_le_arith_mean2_weighted (le_of_lt hα0) (by linarith) (div_nonneg ha (le_of_lt hb))
      (by norm_num) (by ring)
  simp only [Real.one_rpow, mul_one] at h1
  rw [Real.div_rpow ha (le_of_lt hb)] at h1
  have hbα : 0 < b ^ α := Real.rpow_pos_of_pos hb α
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hbα)
  rw [mul_div_cancel₀ _ (ne_of_gt hbα)] at h2
  have hpow : b ^ α * (a / b) = b ^ (α - 1) * a := by
    rw [Real.rpow_sub hb, Real.rpow_one]
    ring
  calc a ^ α ≤ b ^ α * (α * (a / b) + (1 - α)) := h2
    _ = α * (b ^ α * (a / b)) + (1 - α) * b ^ α := by ring
    _ = α * (b ^ (α - 1) * a) + (1 - α) * b ^ α := by rw [hpow]
    _ = b ^ α + α * (b ^ (α - 1) * a - b ^ α) := by ring
    _ = b ^ α + α * b ^ (α - 1) * (a - b) := by
        have hba : b ^ (α - 1) * b = b ^ α := by
          rw [Real.rpow_sub hb, Real.rpow_one, div_mul_cancel₀ _ (ne_of_gt hb)]
        nlinarith

/-- For `f ≥ 0` integrable on `[0, t]` and `f^3` integrable on `[0, t]`, `f^γ` is integrable on `[0, t]` for `γ ∈ [1, 3]`. -/
lemma rpow_intervalIntegrable {f : ℝ → ℝ} {t γ : ℝ} (ht : 0 ≤ t) (hγ1 : 1 ≤ γ) (hγ3 : γ ≤ 3)
    (hf_nn : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hf1 : IntervalIntegrable f volume 0 t)
    (hf3 : IntervalIntegrable (fun x => f x ^ 3) volume 0 t) :
    IntervalIntegrable (fun x => f x ^ γ) volume 0 t := by
  have hmeas : AEStronglyMeasurable (fun x => f x ^ γ) (volume.restrict (Ioc 0 t)) := by
    have h1 : AEStronglyMeasurable f (volume.restrict (Ioc 0 t)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf1).aestronglyMeasurable
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ γ)).comp_aestronglyMeasurable h1
  have hdom : IntegrableOn (fun x => f x + f x ^ 3) (Ioc 0 t) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf1).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf3)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hfx : 0 ≤ f x := hf_nn x (le_of_lt hx.1)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hfx γ)]
  by_cases hle1 : f x ≤ 1
  · have h1 : f x ^ γ ≤ f x ^ (1 : ℝ) := by
      by_cases h0 : f x = 0
      · rw [h0, Real.zero_rpow (by linarith), Real.zero_rpow one_ne_zero]
      · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hfx (Ne.symm h0)) hle1 hγ1
    rw [Real.rpow_one] at h1
    have h3 : 0 ≤ f x ^ 3 := pow_nonneg hfx 3
    linarith
  · have hge1 : 1 ≤ f x := le_of_lt (lt_of_not_ge hle1)
    have h3 : f x ^ γ ≤ f x ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hγ3
    have h3' : f x ^ (3 : ℝ) = f x ^ 3 := by exact_mod_cast Real.rpow_natCast (f x) 3
    rw [h3'] at h3
    linarith

/-- Substitution rule `∫_a^b Φ'(u(s)) * f(s) ds = Φ(u(b)) - Φ(u(a))` for `u(s) = ∫_0^s f`
when `f ≥ 0` is integrable on `[0, t]` and `Φ` is `C^1` on `[-r, u(t) + r]` for some `r > 0`. -/
lemma integral_comp_deriv_of_integral {f Φ Φ' : ℝ → ℝ} {t a b r : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) (hr : 0 < r)
    (hf_nn : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hf_int : IntervalIntegrable f volume 0 t)
    (hΦ : ∀ y ∈ Icc (-r) ((∫ x in (0 : ℝ)..t, f x) + r), HasDerivAt Φ (Φ' y) y)
    (hΦ'_cont : ContinuousOn Φ' (Icc (-r) ((∫ x in (0 : ℝ)..t, f x) + r))) :
    (∫ s in a..b, Φ' (∫ x in (0 : ℝ)..s, f x) * f s) =
      Φ (∫ x in (0 : ℝ)..b, f x) - Φ (∫ x in (0 : ℝ)..a, f x) := by
  set U := ∫ x in (0 : ℝ)..t, f x
  set K := Icc (-r) (U + r)
  have hu_mem : ∀ s ∈ Icc (0 : ℝ) t, (∫ x in (0 : ℝ)..s, f x) ∈ Icc (0 : ℝ) U := by
    intro s hs
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..s, f x :=
      intervalIntegral.integral_nonneg hs.1 (fun x hx => hf_nn x hx.1)
    have h2 : (∫ x in (0 : ℝ)..s, f x) ≤ U := by
      have hint1 : IntervalIntegrable f volume 0 s := hf_int.mono_set (uIcc_sub (le_refl 0) hs.1 hs.2)
      have hint2 : IntervalIntegrable f volume s t := hf_int.mono_set (uIcc_sub hs.1 hs.2 (le_refl t))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hnn : 0 ≤ ∫ x in s..t, f x :=
        intervalIntegral.integral_nonneg hs.2 (fun x hx => hf_nn x (le_trans hs.1 hx.1))
      linarith
    exact ⟨h1, h2⟩
  have hΦ_cont : ContinuousOn Φ K := fun y hy => (hΦ y hy).continuousAt.continuousWithinAt
  have hK_comp : IsCompact K := isCompact_Icc
  have hU_nn : 0 ≤ U := intervalIntegral.integral_nonneg ht (fun x hx => hf_nn x hx.1)
  have hK_ne : K.Nonempty := ⟨0, ⟨by linarith, by linarith⟩⟩
  obtain ⟨yM, _, hyM⟩ := hK_comp.exists_isMaxOn hK_ne hΦ'_cont.abs
  set M := |Φ' yM| + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ y ∈ K, |Φ' y| ≤ M := fun y hy => by
    have := hyM hy; change |Φ' y| ≤ |Φ' yM| at this; linarith
  have hΦ_uc : UniformContinuousOn Φ K := hK_comp.uniformContinuousOn_of_continuous hΦ_cont
  have hΦ'_uc : UniformContinuousOn Φ' K := hK_comp.uniformContinuousOn_of_continuous hΦ'_cont
  suffices h : ∀ δ > 0, |(∫ s in a..b, Φ' (∫ x in (0 : ℝ)..s, f x) * f s) -
      (Φ (∫ x in (0 : ℝ)..b, f x) - Φ (∫ x in (0 : ℝ)..a, f x))| < δ by
    by_contra hne
    have hpos : 0 < |(∫ s in a..b, Φ' (∫ x in (0 : ℝ)..s, f x) * f s) -
        (Φ (∫ x in (0 : ℝ)..b, f x) - Φ (∫ x in (0 : ℝ)..a, f x))| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    exact lt_irrefl _ (h _ hpos)
  intro δ hδ
  rw [Metric.uniformContinuousOn_iff] at hΦ_uc hΦ'_uc
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hΦ_uc (δ / 4) (by linarith)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := hΦ'_uc (δ / (4 * (U + 1))) (by positivity)
  set η := min (min (r / 2) (δ / (4 * M))) (min η₁ η₂)
  have hη_pos : 0 < η := by positivity
  have hf_ind_int : Integrable ((Ioc 0 t).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf_int)
  obtain ⟨g, _, hg_dist, hg_cont, hg_int⟩ :=
    hf_ind_int.exists_hasCompactSupport_integral_sub_le (show 0 < η / 2 by linarith)
  have hdist_Ioc : (∫ x in (0 : ℝ)..t, |f x - g x|) < η := by
    rw [intervalIntegral.integral_of_le ht]
    have hle1 : (∫ x in Ioc 0 t, |f x - g x|) ≤ ∫ x, ‖(Ioc 0 t).indicator f x - g x‖ := by
      have h1 : (∫ x in Ioc 0 t, |f x - g x|) =
          ∫ x in Ioc 0 t, ‖(Ioc 0 t).indicator f x - g x‖ := by
        refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
        simp [Set.indicator_of_mem hx, Real.norm_eq_abs]
      rw [h1]
      exact setIntegral_le_integral (hf_ind_int.sub hg_int).norm
        (Eventually.of_forall (fun _ => norm_nonneg _))
    linarith
  set v : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, g x
  set u : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, f x
  have hvu_dist : ∀ s ∈ Icc (0 : ℝ) t, |v s - u s| < η := by
    intro s hs
    have hf_s : IntervalIntegrable f volume 0 s := hf_int.mono_set (uIcc_sub (le_refl 0) hs.1 hs.2)
    have hg_s : IntervalIntegrable g volume 0 s := hg_cont.intervalIntegrable 0 s
    have hsub : v s - u s = ∫ x in (0 : ℝ)..s, (g x - f x) :=
      (intervalIntegral.integral_sub hg_s hf_s).symm
    rw [hsub]
    have h1 : |∫ x in (0 : ℝ)..s, (g x - f x)| ≤ ∫ x in (0 : ℝ)..s, |f x - g x| := by
      calc |∫ x in (0 : ℝ)..s, (g x - f x)|
        _ ≤ ∫ x in (0 : ℝ)..s, |g x - f x| :=
            intervalIntegral.abs_integral_le_integral_abs hs.1
        _ = ∫ x in (0 : ℝ)..s, |f x - g x| := by
            congr 1; ext x; exact abs_sub_comm (g x) (f x)
    have h2 : (∫ x in (0 : ℝ)..s, |f x - g x|) ≤ ∫ x in (0 : ℝ)..t, |f x - g x| := by
      have habs_int : IntervalIntegrable (fun x => |f x - g x|) volume 0 t :=
        (hf_int.sub (hg_cont.intervalIntegrable 0 t)).abs
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (habs_int.mono_set (uIcc_sub (le_refl 0) hs.1 hs.2))
        (habs_int.mono_set (uIcc_sub hs.1 hs.2 (le_refl t)))
      have hnn : 0 ≤ ∫ x in s..t, |f x - g x| :=
        intervalIntegral.integral_nonneg hs.2 (fun _ _ => abs_nonneg _)
      linarith
    linarith
  have hv_mem : ∀ s ∈ Icc (0 : ℝ) t, v s ∈ K := by
    intro s hs
    have hu := hu_mem s hs
    have hd := hvu_dist s hs
    have hη_half : η ≤ r / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [abs_lt] at hd
    exact ⟨by linarith [hu.1, hd.1], by linarith [hu.2, hd.2]⟩
  have hu_memK : ∀ s ∈ Icc (0 : ℝ) t, u s ∈ K := fun s hs => by
    have hu := hu_mem s hs
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hftc : (∫ s in a..b, Φ' (v s) * g s) = Φ (v b) - Φ (v a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [Set.uIcc_of_le hab] at hs
      have hs0t : s ∈ Icc (0 : ℝ) t := ⟨le_trans ha hs.1, le_trans hs.2 hb⟩
      have hv_deriv : HasDerivAt v (g s) s :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
      exact (hΦ (v s) (hv_mem s hs0t)).comp s hv_deriv
    · have hv_cont : Continuous v :=
        intervalIntegral.continuous_primitive (fun x y => hg_cont.intervalIntegrable x y) 0
      have hcomp_cont : ContinuousOn (fun s => Φ' (v s) * g s) (Icc a b) :=
        (hΦ'_cont.comp hv_cont.continuousOn
          (fun s hs => hv_mem s ⟨le_trans ha hs.1, le_trans hs.2 hb⟩)).mul hg_cont.continuousOn
      exact hcomp_cont.intervalIntegrable_of_Icc hab
  have hΦb : |Φ (v b) - Φ (u b)| < δ / 4 := by
    have hlt : dist (v b) (u b) < η₁ := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le (hvu_dist b ⟨le_trans ha hab, hb⟩)
        (le_trans (min_le_right _ _) (min_le_left _ _))
    simpa [Real.dist_eq] using hη₁ (v b) (hv_mem b ⟨le_trans ha hab, hb⟩)
      (u b) (hu_memK b ⟨le_trans ha hab, hb⟩) hlt
  have hΦa : |Φ (v a) - Φ (u a)| < δ / 4 := by
    have hlt : dist (v a) (u a) < η₁ := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le (hvu_dist a ⟨ha, le_trans hab hb⟩)
        (le_trans (min_le_right _ _) (min_le_left _ _))
    simpa [Real.dist_eq] using hη₁ (v a) (hv_mem a ⟨ha, le_trans hab hb⟩)
      (u a) (hu_memK a ⟨ha, le_trans hab hb⟩) hlt
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) t) := by
    intro s hs
    have h1 : ContinuousOn (fun s => ∫ x in (0 : ℝ)..s, ((Ioc 0 t).indicator f) x) (Icc 0 t) :=
      (intervalIntegral.continuous_primitive (fun x y => hf_ind_int.intervalIntegrable) 0).continuousOn
    refine h1.congr (fun s' hs' => ?_) s hs
    dsimp only [u]
    rw [intervalIntegral.integral_of_le hs'.1, intervalIntegral.integral_of_le hs'.1]
    exact setIntegral_congr_fun measurableSet_Ioc
      (fun x hx => (Set.indicator_of_mem (show x ∈ Ioc 0 t from ⟨hx.1, le_trans hx.2 hs'.2⟩) f).symm)
  have hΦ'u_cont : ContinuousOn (fun s => Φ' (u s)) (Icc a b) :=
    hΦ'_cont.comp (hu_cont.mono (Icc_subset_Icc ha hb))
      (fun s hs => hu_memK s ⟨le_trans ha hs.1, le_trans hs.2 hb⟩)
  have hv_cont : Continuous v :=
    intervalIntegral.continuous_primitive (fun x y => hg_cont.intervalIntegrable x y) 0
  have hΦ'v_cont : ContinuousOn (fun s => Φ' (v s)) (Icc a b) :=
    hΦ'_cont.comp hv_cont.continuousOn
      (fun s hs => hv_mem s ⟨le_trans ha hs.1, le_trans hs.2 hb⟩)
  have hf_ab : IntervalIntegrable f volume a b := hf_int.mono_set (uIcc_sub ha hab hb)
  have hg_ab : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable a b
  have h1_int : IntervalIntegrable (fun s => Φ' (u s) * f s) volume a b :=
    hf_ab.continuousOn_mul (by rwa [Set.uIcc_of_le hab])
  have h2_int : IntervalIntegrable (fun s => Φ' (v s) * g s) volume a b :=
    hg_ab.continuousOn_mul (by rwa [Set.uIcc_of_le hab])
  have h3_int : IntervalIntegrable (fun s => Φ' (v s) * f s) volume a b :=
    hf_ab.continuousOn_mul (by rwa [Set.uIcc_of_le hab])
  have hdiff_int : |(∫ s in a..b, Φ' (u s) * f s) - (∫ s in a..b, Φ' (v s) * g s)| < δ / 2 := by
    have hsplit : (∫ s in a..b, Φ' (u s) * f s) - (∫ s in a..b, Φ' (v s) * g s) =
        (∫ s in a..b, (Φ' (u s) - Φ' (v s)) * f s) + (∫ s in a..b, Φ' (v s) * (f s - g s)) := by
      have hA : (∫ s in a..b, (Φ' (u s) - Φ' (v s)) * f s) =
          (∫ s in a..b, Φ' (u s) * f s) - (∫ s in a..b, Φ' (v s) * f s) := by
        rw [← intervalIntegral.integral_sub h1_int h3_int]
        congr 1; ext s; ring
      have hB : (∫ s in a..b, Φ' (v s) * (f s - g s)) =
          (∫ s in a..b, Φ' (v s) * f s) - (∫ s in a..b, Φ' (v s) * g s) := by
        rw [← intervalIntegral.integral_sub h3_int h2_int]
        congr 1; ext s; ring
      linarith
    rw [hsplit]
    have hterm1 : |∫ s in a..b, (Φ' (u s) - Φ' (v s)) * f s| < δ / 4 := by
      have hle1 : |∫ s in a..b, (Φ' (u s) - Φ' (v s)) * f s| ≤
          ∫ s in a..b, |(Φ' (u s) - Φ' (v s)) * f s| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      have hle2 : (∫ s in a..b, |(Φ' (u s) - Φ' (v s)) * f s|) ≤
          ∫ s in a..b, (δ / (4 * (U + 1))) * f s := by
        refine intervalIntegral.integral_mono_on hab ?_ (hf_ab.const_mul _) ?_
        · exact ((h1_int.sub h3_int).congr (fun s _ => by ring)).abs
        · intro s hs
          have hs0t : s ∈ Icc (0 : ℝ) t := ⟨le_trans ha hs.1, le_trans hs.2 hb⟩
          rw [abs_mul, abs_of_nonneg (hf_nn s hs0t.1)]
          have hlt : dist (u s) (v s) < η₂ := by
            rw [Real.dist_eq, abs_sub_comm]
            exact lt_of_lt_of_le (hvu_dist s hs0t) (le_trans (min_le_right _ _) (min_le_right _ _))
          have hΦ'lt : |Φ' (u s) - Φ' (v s)| < δ / (4 * (U + 1)) := by
            simpa [Real.dist_eq] using hη₂ (u s) (hu_memK s hs0t) (v s) (hv_mem s hs0t) hlt
          exact mul_le_mul_of_nonneg_right (le_of_lt hΦ'lt) (hf_nn s hs0t.1)
      rw [intervalIntegral.integral_const_mul] at hle2
      have hfab_le : (∫ s in a..b, f s) ≤ U := by
        have hsub : (∫ s in a..b, f s) = u b - u a := by
          have := intervalIntegral.integral_add_adjacent_intervals
            (hf_int.mono_set (uIcc_sub (le_refl 0) ha (le_trans hab hb))) hf_ab
          linarith
        have hua := hu_mem a ⟨ha, le_trans hab hb⟩
        have hub := hu_mem b ⟨le_trans ha hab, hb⟩
        dsimp only [u] at hsub
        linarith [hua.1, hub.2]
      have hlt3 : (δ / (4 * (U + 1))) * (∫ s in a..b, f s) < δ / 4 := by
        have hpos1 : 0 < δ / (4 * (U + 1)) := by positivity
        have h1 : (δ / (4 * (U + 1))) * (∫ s in a..b, f s) ≤ (δ / (4 * (U + 1))) * U :=
          mul_le_mul_of_nonneg_left hfab_le (le_of_lt hpos1)
        have h2 : (δ / (4 * (U + 1))) * U < (δ / (4 * (U + 1))) * (U + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hpos1
        have h3 : (δ / (4 * (U + 1))) * (U + 1) = δ / 4 := by
          field_simp [show (U + 1 : ℝ) ≠ 0 by linarith]
        linarith
      linarith
    have hterm2 : |∫ s in a..b, Φ' (v s) * (f s - g s)| < δ / 4 := by
      have hle1 : |∫ s in a..b, Φ' (v s) * (f s - g s)| ≤
          ∫ s in a..b, |Φ' (v s) * (f s - g s)| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      have hle2 : (∫ s in a..b, |Φ' (v s) * (f s - g s)|) ≤
          ∫ s in a..b, M * |f s - g s| := by
        refine intervalIntegral.integral_mono_on hab ?_ ((hf_ab.sub hg_ab).abs.const_mul M) ?_
        · exact ((h3_int.sub h2_int).congr (fun s _ => by ring)).abs
        · intro s hs
          have hs0t : s ∈ Icc (0 : ℝ) t := ⟨le_trans ha hs.1, le_trans hs.2 hb⟩
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hM_bound (v s) (hv_mem s hs0t)) (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hle2
      have habs_le : (∫ s in a..b, |f s - g s|) ≤ ∫ s in (0 : ℝ)..t, |f s - g s| := by
        have habs_int : IntervalIntegrable (fun x => |f x - g x|) volume 0 t :=
          (hf_int.sub (hg_cont.intervalIntegrable 0 t)).abs
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (habs_int.mono_set (uIcc_sub (le_refl 0) (le_trans ha hab) hb))
          (habs_int.mono_set (uIcc_sub (le_trans ha hab) hb (le_refl t)))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (habs_int.mono_set (uIcc_sub (le_refl 0) ha (le_trans hab hb)))
          (habs_int.mono_set (uIcc_sub ha hab hb))
        have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..a, |f x - g x| :=
          intervalIntegral.integral_nonneg ha (fun _ _ => abs_nonneg _)
        have hnn2 : 0 ≤ ∫ x in b..t, |f x - g x| :=
          intervalIntegral.integral_nonneg hb (fun _ _ => abs_nonneg _)
        linarith
      have hη_le : η ≤ δ / (4 * M) := le_trans (min_le_left _ _) (min_le_right _ _)
      have hlt3 : M * (∫ s in (0 : ℝ)..t, |f s - g s|) < δ / 4 := by
        calc M * (∫ s in (0 : ℝ)..t, |f s - g s|)
          _ < M * η := mul_lt_mul_of_pos_left hdist_Ioc hM_pos
          _ ≤ M * (δ / (4 * M)) := mul_le_mul_of_nonneg_left hη_le (le_of_lt hM_pos)
          _ = δ / 4 := by field_simp [ne_of_gt hM_pos]
      have hle3 := mul_le_mul_of_nonneg_left habs_le (le_of_lt hM_pos)
      linarith
    calc |(∫ s in a..b, (Φ' (u s) - Φ' (v s)) * f s) + (∫ s in a..b, Φ' (v s) * (f s - g s))|
      _ ≤ |∫ s in a..b, (Φ' (u s) - Φ' (v s)) * f s| + |∫ s in a..b, Φ' (v s) * (f s - g s)| :=
          abs_add_le _ _
      _ < δ / 2 := by linarith
  have htri : (∫ s in a..b, Φ' (u s) * f s) - (Φ (u b) - Φ (u a)) =
      ((∫ s in a..b, Φ' (u s) * f s) - (∫ s in a..b, Φ' (v s) * g s)) +
      (Φ (v b) - Φ (u b)) - (Φ (v a) - Φ (u a)) := by
    rw [hftc]; ring
  rw [htri]
  have h1 := abs_sub ((∫ s in a..b, Φ' (u s) * f s) - (∫ s in a..b, Φ' (v s) * g s) + (Φ (v b) - Φ (u b)))
    (Φ (v a) - Φ (u a))
  have h2 := abs_add_le ((∫ s in a..b, Φ' (u s) * f s) - (∫ s in a..b, Φ' (v s) * g s))
    (Φ (v b) - Φ (u b))
  linarith

end Mo361284Aux

open MeasureTheory Set Filter Topology Mo361284Aux

theorem OMA.solution : type_of% @OMA.S_mo_361284.main := by
  intro f hf_nn hf1 hf3 hcond t γ ht hγ1 hγ3
  set u : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, f x
  have hu_nn : ∀ s, 0 ≤ s → 0 ≤ u s := fun s hs =>
    intervalIntegral.integral_nonneg hs (fun x hx => hf_nn x hx.1)
  -- Endpoint γ = 1
  by_cases hγ_eq1 : γ = 1
  · subst hγ_eq1
    have hlhs : (∫ x in (0 : ℝ)..t, f x ^ (1 : ℝ)) = u t :=
      intervalIntegral.integral_congr (fun x _ => Real.rpow_one (f x))
    rw [hlhs]
    norm_num
    dsimp only [u]
    linarith
  -- Endpoint γ = 3
  by_cases hγ_eq3 : γ = 3
  · subst hγ_eq3
    have hlhs : (∫ x in (0 : ℝ)..t, f x ^ (3 : ℝ)) = ∫ x in (0 : ℝ)..t, f x ^ 3 :=
      intervalIntegral.integral_congr (fun x _ => by exact_mod_cast Real.rpow_natCast (f x) 3)
    rw [hlhs]
    have hrhs : (1 / ((3 : ℝ) + 1)) * (2 * u t) ^ (((3 : ℝ) + 1) / 2) = (u t) ^ 2 := by
      have h2 : (((3 : ℝ) + 1) / 2) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_natCast]
      ring
    rw [hrhs]
    exact hcond t ht
  -- Interior case: 1 < γ < 3
  have hγ1' : 1 < γ := lt_of_le_of_ne hγ1 (Ne.symm hγ_eq1)
  have hγ3' : γ < 3 := lt_of_le_of_ne hγ3 hγ_eq3
  set α := (γ - 1) / 2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith
  -- Continuity of u on [0, t]
  have hf_ind : Integrable ((Ioc 0 t).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht)).mp (hf1 t ht))
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) t) := by
    intro s hs
    have h1 : ContinuousOn (fun s => ∫ x in (0 : ℝ)..s, ((Ioc 0 t).indicator f) x) (Icc 0 t) :=
      (intervalIntegral.continuous_primitive (fun x y => hf_ind.intervalIntegrable) 0).continuousOn
    refine h1.congr (fun s' hs' => ?_) s hs
    dsimp only [u]
    rw [intervalIntegral.integral_of_le hs'.1, intervalIntegral.integral_of_le hs'.1]
    exact setIntegral_congr_fun measurableSet_Ioc
      (fun x hx => (Set.indicator_of_mem (show x ∈ Ioc 0 t from ⟨hx.1, le_trans hx.2 hs'.2⟩) f).symm)
  -- Show u(s)^2 = ∫_0^s 2 * u(x) * f(x) dx for all s ∈ [0, t]
  have hu_sq : ∀ s ∈ Icc (0 : ℝ) t, (∫ x in (0 : ℝ)..s, 2 * u x * f x) = (u s) ^ 2 := by
    intro s hs
    have hsub := integral_comp_deriv_of_integral (le_of_lt ht) (le_refl 0) hs.1 hs.2 zero_lt_one
      hf_nn (hf1 t ht) (Φ := fun y => y ^ 2) (Φ' := fun y => 2 * y)
      (fun y _ => by simpa using hasDerivAt_pow 2 y)
      (continuous_const.mul continuous_id).continuousOn
    simp only [u, intervalIntegral.integral_same, sq, zero_mul, sub_zero] at hsub ⊢
    exact hsub
  -- Main ε-approximation bound
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      (∫ x in (0 : ℝ)..t, f x ^ γ) ≤ (1 / (γ + 1)) * (2 * u t + ε) ^ ((γ + 1) / 2) := by
    intro ε hε
    set h : ℝ → ℝ := fun x => 2 * u x + ε
    set q : ℝ → ℝ := fun x => f x ^ 3 - h x * f x
    set W : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, q x
    have hh_pos : ∀ x, 0 ≤ x → 0 < h x := fun x hx => by
      have := hu_nn x hx; dsimp only [h]; linarith
    have hh_cont : ContinuousOn h (Icc (0 : ℝ) t) :=
      (continuousOn_const.mul hu_cont).add continuousOn_const
    have hh_pos_on : ∀ y ∈ Icc (-(ε / 4)) (u t + ε / 4), 0 < 2 * y + ε := fun y hy => by
      linarith [hy.1]
    -- q is integrable on [0, t]
    have hhf_int : IntervalIntegrable (fun x => h x * f x) volume 0 t :=
      (hf1 t ht).continuousOn_mul (by rwa [Set.uIcc_of_le (le_of_lt ht)])
    have hq_int : IntervalIntegrable q volume 0 t := (hf3 t ht).sub hhf_int
    -- W(s) ≤ 0 for all s ∈ [0, t]
    have hW_nonpos : ∀ s ∈ Icc (0 : ℝ) t, W s ≤ 0 := by
      intro s hs
      have hq_s : IntervalIntegrable q volume 0 s := hq_int.mono_set (uIcc_sub (le_refl 0) hs.1 hs.2)
      have hf3_s : IntervalIntegrable (fun x => f x ^ 3) volume 0 s :=
        (hf3 t ht).mono_set (uIcc_sub (le_refl 0) hs.1 hs.2)
      have hhf_s : IntervalIntegrable (fun x => h x * f x) volume 0 s :=
        hhf_int.mono_set (uIcc_sub (le_refl 0) hs.1 hs.2)
      have h2uf_s : IntervalIntegrable (fun x => 2 * u x * f x) volume 0 s :=
        ((hf1 t ht).mono_set (uIcc_sub (le_refl 0) hs.1 hs.2)).continuousOn_mul
          (by rw [Set.uIcc_of_le hs.1]; exact continuousOn_const.mul (hu_cont.mono (Icc_subset_Icc_right hs.2)))
      have hεf_s : IntervalIntegrable (fun x => ε * f x) volume 0 s :=
        ((hf1 t ht).mono_set (uIcc_sub (le_refl 0) hs.1 hs.2)).const_mul ε
      have hsplit : (∫ x in (0 : ℝ)..s, h x * f x) = (u s) ^ 2 + ε * u s := by
        have heq : (fun x => h x * f x) = fun x => 2 * u x * f x + ε * f x := by
          ext x; dsimp only [h]; ring
        rw [heq, intervalIntegral.integral_add h2uf_s hεf_s, hu_sq s hs,
            intervalIntegral.integral_const_mul]
      have hW_eq : W s = (∫ x in (0 : ℝ)..s, f x ^ 3) - (u s) ^ 2 - ε * u s := by
        dsimp only [W, q]
        rw [intervalIntegral.integral_sub hf3_s hhf_s, hsplit]
        ring
      rw [hW_eq]
      have hεu : 0 ≤ ε * u s := mul_nonneg (le_of_lt hε) (hu_nn s hs.1)
      by_cases hs0 : s = 0
      · subst hs0; simp [u]
      · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have hc := hcond s hspos
        linarith
    -- Identity A: ∫_0^t h(x)^α * f(x) dx = ((2 u t + ε)^(α+1) - ε^(α+1)) / (2*(α+1))
    have hIdA : (∫ x in (0 : ℝ)..t, h x ^ α * f x) =
        ((2 * u t + ε) ^ (α + 1) - ε ^ (α + 1)) / (2 * (α + 1)) := by
      have hderiv : ∀ y ∈ Icc (-(ε / 4)) (u t + ε / 4),
          HasDerivAt (fun y => (2 * y + ε) ^ (α + 1) / (2 * (α + 1))) ((2 * y + ε) ^ α) y := by
        intro y hy
        have hlin : HasDerivAt (fun y => 2 * y + ε) 2 y := by
          simpa using ((hasDerivAt_id y).const_mul 2).add_const ε
        have hrpow := hlin.rpow_const (Or.inl (ne_of_gt (hh_pos_on y hy))) (p := α + 1)
        have hdiv := hrpow.div_const (2 * (α + 1))
        have heq : 2 * (α + 1) * (2 * y + ε) ^ (α + 1 - 1) / (2 * (α + 1)) = (2 * y + ε) ^ α := by
          have hne : α + 1 ≠ 0 := by linarith
          rw [add_sub_cancel_right]
          field_simp [hne]
        rwa [heq] at hdiv
      have hcont : ContinuousOn (fun y => (2 * y + ε) ^ α) (Icc (-(ε / 4)) (u t + ε / 4)) :=
        ContinuousOn.rpow_const ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
          (fun y hy => Or.inl (ne_of_gt (hh_pos_on y hy)))
      have hsub := integral_comp_deriv_of_integral (le_of_lt ht) (le_refl 0) (le_of_lt ht) (le_refl t)
        (show 0 < ε / 4 by linarith) hf_nn (hf1 t ht) hderiv hcont
      simp only [u, intervalIntegral.integral_same, mul_zero, zero_add] at hsub
      rw [hsub]
      ring
    -- Identity C: for every x ∈ [0, t],
    -- h(x)^(α-1) = h(t)^(α-1) + (1 - α) * ∫ s in x..t, 2 * h(s)^(α-2) * f(s)
    have hIdC : ∀ x ∈ Icc (0 : ℝ) t,
        h x ^ (α - 1) = h t ^ (α - 1) +
          (1 - α) * ∫ s in x..t, 2 * h s ^ (α - 2) * f s := by
      intro x hx
      have hderiv : ∀ y ∈ Icc (-(ε / 4)) (u t + ε / 4),
          HasDerivAt (fun y => (2 * y + ε) ^ (α - 1)) ((α - 1) * (2 * (2 * y + ε) ^ (α - 2))) y := by
        intro y hy
        have hlin : HasDerivAt (fun y => 2 * y + ε) 2 y := by
          simpa using ((hasDerivAt_id y).const_mul 2).add_const ε
        have hrpow := hlin.rpow_const (Or.inl (ne_of_gt (hh_pos_on y hy))) (p := α - 1)
        convert hrpow using 1
        ring_nf
      have hcont : ContinuousOn (fun y => (α - 1) * (2 * (2 * y + ε) ^ (α - 2)))
          (Icc (-(ε / 4)) (u t + ε / 4)) :=
        continuousOn_const.mul (continuousOn_const.mul
          (ContinuousOn.rpow_const ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
            (fun y hy => Or.inl (ne_of_gt (hh_pos_on y hy)))))
      have hsub := integral_comp_deriv_of_integral (le_of_lt ht) hx.1 hx.2 (le_refl t)
        (show 0 < ε / 4 by linarith) hf_nn (hf1 t ht) hderiv hcont
      have hpull : (∫ s in x..t, (α - 1) * (2 * (2 * u s + ε) ^ (α - 2)) * f s) =
          (α - 1) * ∫ s in x..t, 2 * h s ^ (α - 2) * f s := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext s; dsimp only [h]; ring
      rw [hpull] at hsub
      dsimp only [h] at hsub ⊢
      linarith
    -- Identity B via Fubini: ∫_0^t h(x)^(α-1) * q(x) dx ≤ 0
    have hIdB : (∫ x in (0 : ℝ)..t, h x ^ (α - 1) * q x) ≤ 0 := by
      -- Express via Ioc 0 t set integrals
      rw [intervalIntegral.integral_of_le (le_of_lt ht)]
      set g_ker : ℝ → ℝ := fun s => 2 * h s ^ (α - 2) * f s
      have hg_ker_cont : ContinuousOn (fun s => 2 * h s ^ (α - 2)) (Icc (0 : ℝ) t) :=
        continuousOn_const.mul (ContinuousOn.rpow_const hh_cont (fun s hs => Or.inl (ne_of_gt (hh_pos s hs.1))))
      have hg_ker_int : IntegrableOn g_ker (Ioc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht)).mp
          ((hf1 t ht).continuousOn_mul (by rwa [Set.uIcc_of_le (le_of_lt ht)]))
      have hq_int_Ioc : IntegrableOn q (Ioc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht)).mp hq_int
      -- Replace h(x)^(α-1) using hIdC on Ioc 0 t
      have hrew : (∫ x in Ioc 0 t, h x ^ (α - 1) * q x) =
          h t ^ (α - 1) * W t +
          (1 - α) * ∫ x in Ioc 0 t, (∫ s in Ioc 0 t, if x ≤ s then g_ker s * q x else 0) := by
        have h1 : (∫ x in Ioc 0 t, h x ^ (α - 1) * q x) =
            ∫ x in Ioc 0 t, (h t ^ (α - 1) * q x +
              (1 - α) * (∫ s in Ioc 0 t, if x ≤ s then g_ker s * q x else 0)) := by
          refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
          have hxIcc : x ∈ Icc (0 : ℝ) t := ⟨le_of_lt hx.1, hx.2⟩
          rw [hIdC x hxIcc, add_mul, mul_assoc]
          congr 2
          rw [intervalIntegral.integral_of_le hx.2, ← integral_mul_const]
          have hind : (∫ s in Ioc x t, g_ker s * q x) =
              ∫ s in Ioc 0 t, (Ioc x t).indicator (fun s => g_ker s * q x) s := by
            rw [setIntegral_indicator measurableSet_Ioc,
                inter_eq_right.mpr (Ioc_subset_Ioc_left (le_of_lt hx.1))]
          rw [hind]
          -- Agree a.e. on Ioc 0 t (differ only at the single point s = x)
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hne_ae : ∀ᵐ s ∂volume, s ≠ x := by
            rw [ae_iff]
            have : {s : ℝ | ¬ s ≠ x} = {x} := by ext s; simp
            rw [this, measure_singleton]
          filter_upwards [hne_ae] with s hsne hs
          by_cases hle : x ≤ s
          · have hlt : x < s := lt_of_le_of_ne hle hsne.symm
            simp [Set.indicator_of_mem (show s ∈ Ioc x t from ⟨hlt, hs.2⟩), hle]
          · have hnot : s ∉ Ioc x t := fun h => hle (le_of_lt h.1)
            simp [Set.indicator_of_notMem hnot, hle]
        rw [h1]
        have hint_left : IntegrableOn (fun x => h t ^ (α - 1) * q x) (Ioc 0 t) volume :=
          hq_int_Ioc.const_mul _
        -- Integrability of the product kernel on (Ioc 0 t) × (Ioc 0 t)
        have hprod_int : Integrable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then g_ker p.2 * q p.1 else 0)
            ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
          have hfull : Integrable (fun p : ℝ × ℝ => q p.1 * g_ker p.2)
              ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
            hq_int_Ioc.mul_prod hg_ker_int
          have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
            isClosed_le continuous_fst continuous_snd |>.measurableSet
          have hind_int := hfull.indicator hmeas_set
          refine hind_int.congr (Eventually.of_forall (fun p => ?_))
          by_cases hle : p.1 ≤ p.2
          · simp [Set.indicator_of_mem hle, hle, mul_comm]
          · simp [Set.indicator_of_notMem hle, hle]
        have hint_right : IntegrableOn
            (fun x => (1 - α) * ∫ s in Ioc 0 t, if x ≤ s then g_ker s * q x else 0)
            (Ioc 0 t) volume :=
          (hprod_int.integral_prod_left).const_mul _
        rw [integral_add hint_left hint_right, integral_const_mul, integral_const_mul,
            ← intervalIntegral.integral_of_le (le_of_lt ht)]
      rw [hrew]
      -- Swap order of integration via Fubini
      have hprod_int : Integrable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then g_ker p.2 * q p.1 else 0)
          ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
        have hfull : Integrable (fun p : ℝ × ℝ => q p.1 * g_ker p.2)
            ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
          hq_int_Ioc.mul_prod hg_ker_int
        have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
          isClosed_le continuous_fst continuous_snd |>.measurableSet
        refine (hfull.indicator hmeas_set).congr (Eventually.of_forall (fun p => ?_))
        by_cases hle : p.1 ≤ p.2
        · simp [Set.indicator_of_mem hle, hle, mul_comm]
        · simp [Set.indicator_of_notMem hle, hle]
      rw [integral_integral_swap hprod_int]
      have hswap_eq : (∫ s in Ioc 0 t, ∫ x in Ioc 0 t, if x ≤ s then g_ker s * q x else 0) =
          ∫ s in Ioc 0 t, g_ker s * W s := by
        refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
        have hind : (∫ x in Ioc 0 t, if x ≤ s then g_ker s * q x else 0) =
            ∫ x in Ioc 0 t, (Ioc 0 s).indicator (fun x => g_ker s * q x) x := by
          refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
          by_cases hle : x ≤ s
          · simp [Set.indicator_of_mem (show x ∈ Ioc 0 s from ⟨hx.1, hle⟩), hle]
          · simp [Set.indicator_of_notMem (show x ∉ Ioc 0 s from fun h => hle h.2), hle]
        rw [hind, setIntegral_indicator measurableSet_Ioc]
        have hinter : Ioc 0 t ∩ Ioc 0 s = Ioc 0 s :=
          inter_eq_right.mpr (Ioc_subset_Ioc_right hs.2)
        rw [hinter, integral_const_mul, ← intervalIntegral.integral_of_le (le_of_lt hs.1)]
      rw [hswap_eq]
      have hterm1 : h t ^ (α - 1) * W t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.rpow_pos_of_pos (hh_pos t (le_of_lt ht)) _))
          (hW_nonpos t ⟨le_of_lt ht, le_refl t⟩)
      have hterm2 : (∫ s in Ioc 0 t, g_ker s * W s) ≤ 0 := by
        refine setIntegral_nonpos measurableSet_Ioc (fun s hs => ?_)
        have hg_nn : 0 ≤ g_ker s := by
          dsimp only [g_ker]
          exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos (hh_pos s (le_of_lt hs.1)) _)))
            (hf_nn s (le_of_lt hs.1))
        exact mul_nonpos_of_nonneg_of_nonpos hg_nn (hW_nonpos s ⟨le_of_lt hs.1, hs.2⟩)
      nlinarith
    -- Pointwise concavity bound on [0, t] and integrate!
    have hpw : ∀ x ∈ Icc (0 : ℝ) t,
        f x ^ γ ≤ h x ^ α * f x + α * (h x ^ (α - 1) * q x) := by
      intro x hx
      have hfx : 0 ≤ f x := hf_nn x hx.1
      have hconc := rpow_le_tangent hα0 hα1 (sq_nonneg (f x)) (hh_pos x hx.1)
      have hmul := mul_le_mul_of_nonneg_right hconc hfx
      have hpow_eq : (f x ^ 2) ^ α * f x = f x ^ γ := by
        by_cases h0 : f x = 0
        · rw [h0]
          simp [Real.zero_rpow (by linarith : α ≠ 0), Real.zero_rpow (by linarith : γ ≠ 0)]
        · have hpos : 0 < f x := lt_of_le_of_ne hfx (Ne.symm h0)
          rw [show f x ^ 2 = f x ^ (2 : ℝ) by exact_mod_cast (Real.rpow_natCast (f x) 2).symm,
              ← Real.rpow_mul hfx, ← Real.rpow_add_one (ne_of_gt hpos)]
          congr 1; dsimp only [α]; ring
      rw [hpow_eq] at hmul
      calc f x ^ γ ≤ (h x ^ α + α * h x ^ (α - 1) * (f x ^ 2 - h x)) * f x := hmul
        _ = h x ^ α * f x + α * (h x ^ (α - 1) * q x) := by dsimp only [q]; ring
    have hfγ_int : IntervalIntegrable (fun x => f x ^ γ) volume 0 t :=
      rpow_intervalIntegrable (le_of_lt ht) hγ1 hγ3 hf_nn (hf1 t ht) (hf3 t ht)
    have hA_int : IntervalIntegrable (fun x => h x ^ α * f x) volume 0 t :=
      (hf1 t ht).continuousOn_mul (by
        rw [Set.uIcc_of_le (le_of_lt ht)]
        exact ContinuousOn.rpow_const hh_cont (fun s hs => Or.inl (ne_of_gt (hh_pos s hs.1))))
    have hB_int : IntervalIntegrable (fun x => h x ^ (α - 1) * q x) volume 0 t :=
      hq_int.continuousOn_mul (by
        rw [Set.uIcc_of_le (le_of_lt ht)]
        exact ContinuousOn.rpow_const hh_cont (fun s hs => Or.inl (ne_of_gt (hh_pos s hs.1))))
    have hint_le : (∫ x in (0 : ℝ)..t, f x ^ γ) ≤
        ∫ x in (0 : ℝ)..t, (h x ^ α * f x + α * (h x ^ (α - 1) * q x)) :=
      intervalIntegral.integral_mono_on (le_of_lt ht) hfγ_int (hA_int.add (hB_int.const_mul α)) hpw
    rw [intervalIntegral.integral_add hA_int (hB_int.const_mul α),
        intervalIntegral.integral_const_mul, hIdA] at hint_le
    have hε_pow : 0 ≤ ε ^ (α + 1) := le_of_lt (Real.rpow_pos_of_pos hε _)
    have hexp : α + 1 = (γ + 1) / 2 := by dsimp only [α]; ring
    have hden : 2 * (α + 1) = γ + 1 := by dsimp only [α]; ring
    rw [hden, hexp] at hint_le
    have hpos_den : 0 < γ + 1 := by linarith
    have hle_rhs : ((2 * u t + ε) ^ ((γ + 1) / 2) - ε ^ ((γ + 1) / 2)) / (γ + 1) ≤
        (1 / (γ + 1)) * (2 * u t + ε) ^ ((γ + 1) / 2) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ ε ^ ((γ + 1) / 2) from le_of_lt (Real.rpow_pos_of_pos hε _)])
        (le_of_lt hpos_den)
    nlinarith
  -- Pass to the limit ε → 0+
  have htend : Tendsto (fun ε : ℝ => (1 / (γ + 1)) * (2 * u t + ε) ^ ((γ + 1) / 2))
      (𝓝[>] 0) (𝓝 ((1 / (γ + 1)) * (2 * u t) ^ ((γ + 1) / 2))) := by
    have hcont : Continuous (fun ε : ℝ => (1 / (γ + 1)) * (2 * u t + ε) ^ ((γ + 1) / 2)) :=
      continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp
        (continuous_const.add continuous_id))
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall (fun ε hε => hbound_eps ε hε))
