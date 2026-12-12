import OMAStatements.S_mo_157686
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology

private lemma moment {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (∫ s : ℝ in Ioi 0, s^k * (b * exp (-(b*s)))) = k.factorial / b^k := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (k : ℝ) + 1 by positivity) hb
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_add_one (by positivity)] at h
  simp only [Real.rpow_natCast] at h
  simp_rw [show ∀ s : ℝ, s^k * (b * exp (-(b*s))) = b * (s^k * exp (-(b*s))) from
    fun s => by ring]
  rw [integral_const_mul, h, div_pow]
  field_simp
  exact one_pow _

theorem OMA.solution : type_of% @OMA.S_mo_157686.main := by
  intro Ω _ P _ A r h
  have lim (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n => ENNReal.ofReal (exp (-(r n * t)))) atTop (𝓝 (P (⋂ n, A t n))) := by
    have hu := tendsto_measure_iInter_atTop (μ := P)
      (fun n => ((h t ht).2 n).1.nullMeasurableSet) (h t ht).1
      ⟨0,measure_ne_top P _⟩
    exact hu.congr fun n => ((h t ht).2 n).2
  constructor
  · intro b _ hr
    have hs (t : ℝ) (ht : 0 < t) := tendsto_nhds_unique (lim t ht)
      (ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp (hr.mul_const t).neg))
    refine ⟨hs, fun hb => ⟨?_,?_⟩⟩
    · intro t ht
      rw [hs t ht, ENNReal.toReal_ofReal (exp_pos _).le, cdf_expMeasure_eq hb, if_pos ht.le]
      ring
    · intro k
      refine ⟨?_,moment hb k⟩
      by_contra hn
      have hz := moment hb k
      rw [integral_undef hn] at hz
      exact (by positivity : 0 < (k.factorial : ℝ) / b^k).ne hz
  · intro hr
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < q
    · have hp : (0 : ℝ) < q := by exact_mod_cast hq
      have hl := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (hr.atTop_mul_const hp))
      have hz : P (⋂ n, A q n) = 0 := by
        simpa [Function.comp_def] using tendsto_nhds_unique (lim q hp) (ENNReal.tendsto_ofReal hl)
      filter_upwards [compl_mem_ae_iff.mpr hz] with ω hw
      intro _
      simpa only [mem_compl_iff, mem_iInter, not_forall] using hw
    · exact Eventually.of_forall fun _ h' => (hq h').elim
