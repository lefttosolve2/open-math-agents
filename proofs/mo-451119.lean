import OMAStatements.S_mo_451119
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set Complex OMA.S_mo_451119
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_451119.main := by
  intro E _ _ _ _ u t
  have hc : Continuous (phase u) := by unfold phase; fun_prop
  have hn (x : E) : ‖phase u x‖ = 1 := norm_exp_I_mul_ofReal _
  have finite (ν : Measure E) [IsFiniteMeasure ν] :
      HasSum (weight ν u t) (jump ν u t) := by
    have hi : Integrable (phase u) ν :=
      (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => (hn x).le)
    let z := (t : ℂ) * ∫ x, phase u x ∂ν
    have hh : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (exp z) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp z
    have he : jump ν u t = exp (-(t : ℂ) * (ν.real univ : ℂ)) * exp z := by
      rw [jump, integral_sub hi (integrable_const _), integral_const,
        Complex.real_smul, mul_one, ← exp_add]
      unfold z
      congr 1
      ring
    rw [he]
    exact hh.mul_left _
  refine ⟨fun ν inst => @finite ν inst, ?_⟩
  intro ν hi
  let f := fun x => phase u x - 1
  have hf : Integrable f ν := by
    refine (hi.const_mul (‖u‖ + 2)).mono' (hc.sub continuous_const).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro x
    change ‖phase u x - 1‖ ≤ (‖u‖ + 2) * min ‖x‖ 1
    rcases le_total ‖x‖ 1 with h | h
    · rw [min_eq_left h]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((u.le_opNorm x).trans ?_)
      nlinarith [norm_nonneg x]
    · rw [min_eq_right h, mul_one]
      have h' := norm_sub_le (phase u x) 1
      rw [hn, norm_one] at h'
      linarith [norm_nonneg u]
  have hg : Integrable (correction u) ν := by
    have cm : Continuous (fun x => I * (u x : ℂ)) := by fun_prop
    have hm : MeasurableSet {x : E | ‖x‖ < 1} := measurableSet_lt measurable_norm measurable_const
    refine (hi.const_mul ‖u‖).mono' ?_ (Eventually.of_forall ?_)
    · exact cm.aestronglyMeasurable.indicator hm
    · intro x
      change ‖correction u x‖ ≤ ‖u‖ * min ‖x‖ 1
      unfold correction
      split
      · rename_i h
        rw [norm_mul, norm_I, one_mul, norm_real, min_eq_left h.le]
        exact u.le_opNorm x
      · rw [norm_zero]
        exact mul_nonneg (norm_nonneg _) (le_min (norm_nonneg _) zero_le_one)
  let A := fun r : ℝ => {x : E | r ≤ ‖x‖}
  have hm (r : ℝ) : MeasurableSet (A r) := measurableSet_le measurable_const measurable_norm
  have fin (r : ℝ) (hr : 0 < r) : ν (A r) < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) (hi.measure_ge_lt_top (lt_min hr zero_lt_one))
    intro x hx
    change r ≤ ‖x‖ at hx
    change min r 1 ≤ min ‖x‖ 1
    exact le_min ((min_le_left r 1).trans hx) (min_le_right r 1)
  refine ⟨hf,hg,integral_sub hf hg,fin,?_⟩
  have hlim : Tendsto (fun r => ∫ x, (A r).indicator f x ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      (Eventually.of_forall fun r => hf.aestronglyMeasurable.indicator (hm r))
      (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_) hf.norm
      (Eventually.of_forall fun x => ?_)
    · by_cases h : x ∈ A r <;> simp [h]
    · by_cases h : x = 0
      · subst x
        have hz : f 0 = 0 := by simp [f,phase]
        apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun r => by
          by_cases hr : (0 : E) ∈ A r <;> simp [hr,hz]
      · apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr h))]
          with r hr
        exact (indicator_of_mem (show x ∈ A r from le_of_lt hr) f).symm
  apply (hlim.const_mul (t : ℂ)).cexp.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  let : IsFiniteMeasure (ν.restrict (A r)) := ⟨by rw [Measure.restrict_apply_univ]; exact fin r hr⟩
  rw [integral_indicator (hm r)]
  exact (finite (ν.restrict (A r))).tsum_eq.symm
