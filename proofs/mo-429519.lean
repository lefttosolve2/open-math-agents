import OMAStatements.S_mo_429519

-- Problem: mo-429519
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_429519.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open OMA.S_mo_429519

namespace MO429519

noncomputable def mixture (n : ℕ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • gaussianReal (n : ℝ) (n : ℝ≥0) +
  (2 : ℝ≥0∞)⁻¹ • gaussianReal (-(n : ℝ)) (n : ℝ≥0)

noncomputable def cumulant (t : ℝ) : ℝ := t ^ 2 / 2 + |t|

theorem mixture_probability (n : ℕ) : IsProbabilityMeasure (mixture n) := by
  constructor
  simp [mixture, Measure.add_apply, Measure.smul_apply, ENNReal.inv_two_add_inv_two]

theorem half_integrable (m : ℝ) (n : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x))
      ((2 : ℝ≥0∞)⁻¹ • gaussianReal m (n : ℝ≥0)) :=
  (integrable_exp_mul_gaussianReal t).smul_measure (by norm_num)

theorem mixture_integrable (n : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (mixture n) :=
  (half_integrable _ n t).add_measure (half_integrable _ n t)

theorem mixture_mgf (n : ℕ) (t : ℝ) :
    mgf id (mixture n) t =
      (Real.exp ((n : ℝ)*t + n*t^2/2) + Real.exp (-(n : ℝ)*t + n*t^2/2))/2 := by
  rw [mixture, mgf_add_measure (X := id) (half_integrable (n : ℝ) n t) (half_integrable (-(n : ℝ)) n t)]
  simp only [mgf_smul_measure, mgf_id_gaussianReal]
  norm_num
  ring

theorem log_average_bounds (u v : ℝ) :
    max u v - Real.log 2 ≤ Real.log ((Real.exp u + Real.exp v)/2) ∧
    Real.log ((Real.exp u + Real.exp v)/2) ≤ max u v := by
  have hpos : 0 < Real.exp (max u v) / 2 := by positivity
  have h₁ : Real.exp (max u v) / 2 ≤ (Real.exp u + Real.exp v)/2 := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]
      linarith [Real.exp_pos u]
    · rw [max_eq_left h]
      linarith [Real.exp_pos v]
  have h₂ : (Real.exp u + Real.exp v)/2 ≤ Real.exp (max u v) := by
    linarith [Real.exp_le_exp.mpr (le_max_left u v), Real.exp_le_exp.mpr (le_max_right u v)]
  constructor
  · simpa [Real.log_div (Real.exp_ne_zero _) (by norm_num : (2:ℝ) ≠ 0)] using
      Real.log_le_log hpos h₁
  · simpa using Real.log_le_log (hpos.trans_le h₁) h₂

theorem cumulant_bounds (n : ℕ) (hn : 0 < n) (t : ℝ) :
    cumulant t - Real.log 2 / n ≤ cgf id (mixture n) t / n ∧
    cgf id (mixture n) t / n ≤ cumulant t := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : max ((n : ℝ)*t + n*t^2/2) (-(n : ℝ)*t + n*t^2/2) =
      (n : ℝ) * cumulant t := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left (by nlinarith [mul_nonneg hn'.le ht]), cumulant, abs_of_nonneg ht]
      ring
    · rw [max_eq_right (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hn'.le ht]), cumulant,
          abs_of_nonpos ht]
      ring
  have h := log_average_bounds ((n : ℝ)*t + n*t^2/2) (-(n : ℝ)*t + n*t^2/2)
  rw [hm] at h
  rw [cgf, mixture_mgf]
  constructor
  · apply (le_div_iff₀ hn').mpr
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [h.1]
  · apply (div_le_iff₀ hn').mpr
    linarith [h.2]

theorem cumulant_limit (t : ℝ) :
    Tendsto (fun n : ℕ => cgf id (mixture n) t / n) atTop (𝓝 (cumulant t)) := by
  have hl : Tendsto (fun n : ℕ => cumulant t - Real.log 2 / n) atTop (𝓝 (cumulant t)) := by
    simpa using (tendsto_const_nhds (x := cumulant t) (f := (atTop : Filter ℕ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (cumulant_bounds n hn t).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (cumulant_bounds n hn t).2

theorem cumulant_strict : StrictConvexOn ℝ univ cumulant := by
  have hs := (show Even (2 : ℕ) by decide).strictConvexOn_pow (by decide)
  have habs : ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => |x|) := convexOn_norm convex_univ
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h₁ := hs.2 hx hy hxy ha hb hab
  have h₂ := habs.2 hx hy ha.le hb.le hab
  simp only [cumulant, smul_eq_mul] at *
  linarith

theorem legendre_gap {a : ℝ} (ha : a ∈ Ioo (-(1/2 : ℝ)) (1/2)) :
    OMA.S_mo_429519.legendre cumulant a = 0 := by
  have ha' : |a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  apply le_antisymm
  · apply iSup_le
    intro t
    have ht : t*a ≤ |t| := calc
      t*a ≤ |t*a| := le_abs_self _
      _ = |t| * |a| := abs_mul _ _
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left ha' (abs_nonneg _)
      _ = _ := mul_one _
    change ((t*a - cumulant t : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
    apply EReal.coe_le_coe_iff.mpr
    dsimp [cumulant]
    nlinarith [sq_nonneg t]
  · calc
      (0 : EReal) = ((0*a - cumulant 0 : ℝ) : EReal) := by norm_num [cumulant]
      _ ≤ _ := le_iSup (fun t : ℝ => ((t*a - cumulant t : ℝ) : EReal)) (0 : ℝ)

lemma tail_bound (μ : ℕ → Measure ℝ)
    (hμ : ∀ n : ℕ, μ n =
      (2 : ℝ≥0∞)⁻¹ • gaussianReal (n : ℝ) (n : ℝ≥0) +
      (2 : ℝ≥0∞)⁻¹ • gaussianReal (-(n : ℝ)) (n : ℝ≥0))
    (n : ℕ) (hn : 0 < n) :
    scaledLog n (μ n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' Ioo (-(1/2 : ℝ)) (1/2))) ≤
      ((-(1/8 : ℝ)) : EReal) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let A := (fun x : ℝ => x / (n : ℝ)) ⁻¹' Ioo (-(1/2 : ℝ)) (1/2)
  let B := ENNReal.ofReal (Real.exp (-(n : ℝ) / 8))
  have hleft : gaussianReal (n : ℝ) (n : ℝ≥0) A ≤ B := by
    have hsub : A ⊆ {x : ℝ | id x ≤ (n : ℝ) / 2} := by
      intro x hx
      have hh : x / (n : ℝ) < 1 / 2 := hx.2
      change x ≤ (n : ℝ) / 2
      linarith [(div_lt_iff₀ hp).mp hh]
    refine (measure_mono hsub).trans ?_
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2
    have h := measure_le_le_exp_mul_mgf (μ := gaussianReal (n : ℝ) (n : ℝ≥0))
      (X := id) (t := -(1/2 : ℝ)) ((n : ℝ) / 2) (by norm_num)
      (integrable_exp_mul_gaussianReal _)
    refine h.trans (le_of_eq ?_)
    rw [mgf_id_gaussianReal, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hright : gaussianReal (-(n : ℝ)) (n : ℝ≥0) A ≤ B := by
    have hsub : A ⊆ {x : ℝ | -(n : ℝ) / 2 ≤ id x} := by
      intro x hx
      have hh : -(1/2 : ℝ) < x / (n : ℝ) := hx.1
      change -(n : ℝ) / 2 ≤ x
      linarith [(lt_div_iff₀ hp).mp hh]
    refine (measure_mono hsub).trans ?_
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2
    have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal (-(n : ℝ)) (n : ℝ≥0))
      (X := id) (t := (1/2 : ℝ)) (-(n : ℝ) / 2) (by norm_num)
      (integrable_exp_mul_gaussianReal _)
    refine h.trans (le_of_eq ?_)
    rw [mgf_id_gaussianReal, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hab : μ n A ≤ B := by
    rw [hμ n, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
      smul_eq_mul]
    calc
      _ ≤ (2 : ℝ≥0∞)⁻¹ * B + (2 : ℝ≥0∞)⁻¹ * B := by gcongr
      _ = B := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hlog := ENNReal.log_monotone hab
  change (μ n A).log ≤ (ENNReal.ofReal (Real.exp (-(n : ℝ) / 8))).log at hlog
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
  change (((1 / (n : ℝ) : ℝ) : EReal) * (μ n A).log) ≤ _
  refine (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 (by positivity))).trans ?_
  rw [← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  apply le_of_eq
  field_simp [ne_of_gt hp]

theorem gap_infi :
    (⨅ a : Ioo (-(1/2 : ℝ)) (1/2), OMA.S_mo_429519.legendre cumulant a) = 0 := by
  have hzero : (0 : ℝ) ∈ Ioo (-(1/2 : ℝ)) (1/2) := ⟨by norm_num, by norm_num⟩
  apply le_antisymm
  · exact (iInf_le _ (⟨0, hzero⟩ : Ioo (-(1/2 : ℝ)) (1/2))).trans
      (legendre_gap hzero).le
  · exact le_iInf fun a => (legendre_gap a.property).ge

theorem gap_contradiction (h : OMA.S_mo_429519.hasLDP mixture cumulant) : False := by
  have hlow := h.2 (Ioo (-(1/2 : ℝ)) (1/2)) isOpen_Ioo
  rw [gap_infi, neg_zero] at hlow
  have he : ∀ᶠ n : ℕ in atTop,
      OMA.S_mo_429519.scaledLog n
        (mixture n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' Ioo (-(1/2 : ℝ)) (1/2))) ≤
        ((-(1/8 : ℝ)) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact tail_bound mixture (fun _ => rfl) n hn
  have hneg : ((-(1/8 : ℝ)) : EReal) < 0 := by
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  exact (not_le_of_gt hneg) (hlow.trans (liminf_le_of_frequently_le he.frequently))

end MO429519

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429519.main) := by
  intro h
  exact MO429519.gap_contradiction
    (h MO429519.mixture (fun n _ => MO429519.mixture_probability n)
      (fun n t _ => MO429519.mixture_integrable n t) MO429519.cumulant
      MO429519.cumulant_limit MO429519.cumulant_strict).1
