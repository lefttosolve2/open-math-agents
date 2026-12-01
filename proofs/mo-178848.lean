import OMAStatements.S_mo_178848

-- Problem: Regularity of finite variation kernels in the (intersection) of the semimartingale spaces $H^p$
-- Upstream: formal-conjectures statements/mo-178848.lean:0 (declaration OMA.S_mo_178848.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
A deterministic witness works for every time set and both questions: `Ω` is a point, `M = 0`,
and `b_s = s^{-1/2}` on `(0, 1]`, zero elsewhere. Then `b` is integrable (exponent `-1/2 > -1`),
so `A_t = ∫_{(0,t]} b` is continuous, nondecreasing and bounded (finite variation), and every
moment of the deterministic number `∫ b` is finite. But `|b_s|² = 1/s` is not integrable on any
`(0, c)`, `c > 0`, so `∫ |b_s|² ds = ∞` on every requested time interval.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace OMA.MO178848Proof

/-- The kernel `s^{-1/2}` on `(0, 1]`. -/
noncomputable def g : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun s => s ^ (-(1 / 2 : ℝ)))

lemma g_nonneg (s : ℝ) : 0 ≤ g s := by
  unfold g
  by_cases hs : s ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem hs]; exact Real.rpow_nonneg hs.1.le _
  · rw [indicator_of_notMem hs]

lemma g_measurable : Measurable g :=
  (measurable_id.pow_const _).indicator measurableSet_Ioc

lemma g_integrable : Integrable g := by
  unfold g
  rw [integrable_indicator_iff measurableSet_Ioc]
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)

/-- `∫ |g|² = ∞` on `(0, c)` for every `c ∈ (0, 1]`. -/
lemma g_sq_infinite {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∫⁻ s in Ioo 0 c, ‖g s‖ₑ ^ (2 : ℝ) = ∞ := by
  have heq : ∀ s ∈ Ioo (0:ℝ) c, ‖g s‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (s ^ (-1 : ℝ)) := by
    intro s hs
    have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1, hs.2.le.trans hc1⟩
    rw [Real.enorm_eq_ofReal (g_nonneg s), ENNReal.ofReal_rpow_of_nonneg (g_nonneg s) (by norm_num)]
    unfold g
    rw [indicator_of_mem hs', ← Real.rpow_mul hs.1.le, show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num]
  rw [setLIntegral_congr_fun measurableSet_Ioo heq]
  by_contra hfin
  have hint : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioo 0 c) := by
    refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.2 hfin
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs =>
        Real.rpow_nonneg hs.1.le _)
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hc).1 hint
  norm_num at this

/-- The primitive `A_t = ∫_{(0,t]} g`. -/
noncomputable def F (t : ℝ) : ℝ := ∫ s in Ioc 0 t, g s

lemma F_mono : Monotone F := by
  intro x y hxy
  exact setIntegral_mono_set g_integrable.integrableOn
    (Eventually.of_forall fun s => g_nonneg s) (Ioc_subset_Ioc_right hxy).eventuallyLE

lemma F_nonneg (t : ℝ) : 0 ≤ F t := setIntegral_nonneg measurableSet_Ioc fun s _ => g_nonneg s

lemma F_le (t : ℝ) : F t ≤ ∫ s, g s := by
  unfold F
  exact setIntegral_le_integral g_integrable (Eventually.of_forall fun s => g_nonneg s)

lemma F_cont : Continuous fun t : ℝ≥0 => F t := by
  have hprim := intervalIntegral.continuous_primitive
    (fun a b => g_integrable.intervalIntegrable (a := a) (b := b)) 0
  refine (hprim.comp NNReal.continuous_coe).congr fun t => ?_
  simp only [Function.comp, F]
  exact intervalIntegral.integral_of_le t.2

theorem witness (t : Option ℝ≥0) (ht : ∀ u, t = some u → 0 < u) (all : Bool) :
    OMA.S_mo_178848.HasCounterexample t all := by
  let D : OMA.S_mo_178848.Decomposition Unit (Measure.dirac ()) :=
    { filtration := ⊤
      M := fun _ _ => 0
      A := fun t _ => F t
      b := fun s _ => g s
      local_martingale := Locally.of_prop (martingale_zero ℝ _ _)
      continuous_M := ae_of_all _ fun _ => continuous_const
      adapted_A := fun _ => stronglyMeasurable_const
      continuous_A := ae_of_all _ fun _ => F_cont
      finite_variation_A := ae_of_all _ fun _ =>
        ((F_mono.comp NNReal.coe_mono).monotoneOn univ).boundedVariationOn (C := ∫ s, g s)
          fun x _ => by
            rw [abs_of_nonneg (F_nonneg x)]; exact F_le x
      measurable_b := g_measurable.comp measurable_fst
      integrable_b := ae_of_all _ fun _ => g_integrable.integrableOn
      integral_A := ae_of_all _ fun _ _ => rfl }
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, D, 2, by norm_num, ?_, Or.inl ?_⟩
  · intro r hr _
    rw [lintegral_dirac]
    exact ENNReal.rpow_lt_top_of_nonneg (by linarith) enorm_ne_top
  · rw [ae_dirac_iff (MeasurableSet.of_discrete)]
    simp only [not_lt, top_le_iff]
    -- choose `c ∈ (0,1]` with `(0, c) ⊆` the time set
    obtain ⟨c, hc, hc1, hsub⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Ioo 0 c ⊆ OMA.S_mo_178848.timeSet t := by
      cases t with
      | none => exact ⟨1, one_pos, le_rfl, fun s hs => hs.1⟩
      | some u =>
        have hu : (0:ℝ) < u := ht u rfl
        refine ⟨min (u:ℝ) 1, lt_min hu one_pos, min_le_right _ _, fun s hs => ⟨hs.1, ?_⟩⟩
        exact hs.2.le.trans (min_le_left _ _)
    have := g_sq_infinite hc hc1
    rw [eq_top_iff, ← this]
    exact lintegral_mono_set hsub

end OMA.MO178848Proof

theorem OMA.solution : type_of% @OMA.S_mo_178848.main := by
  intro t ht
  exact ⟨OMA.MO178848Proof.witness t ht false, OMA.MO178848Proof.witness t ht true⟩
