import OMAStatements.S_mo_264972
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

private noncomputable def spike (x : ℝ) : ℝ :=
  (Set.range ((↑) : ℚ → ℝ)).indicator (fun _ => (1 : ℝ)) x

private lemma spike_discontinuous (t : ℝ) : ¬ ContinuousAt spike t := by
  intro hc
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hc (1/3) (by norm_num)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show t < t + δ by linarith)
  obtain ⟨z, hz, hz', hz''⟩ := exists_irrational_btwn (show t < t + δ by linarith)
  have h₁ := h (show dist (r : ℝ) t < δ by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)]; linarith)
  have h₂ := h (show dist z t < δ by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz')]; linarith)
  have er : spike r = 1 := by
    have hrange : (r : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨r, rfl⟩
    exact Set.indicator_of_mem hrange (fun _ => (1 : ℝ))
  have ez : spike z = 0 := Set.indicator_of_notMem hz _
  rw [er, Real.dist_eq, abs_lt] at h₁
  rw [ez, Real.dist_eq, abs_lt] at h₂
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_264972.main := by
  intro Ω _ P _ Y m v hv hY hG hm hc
  let X := fun t ω => Y t ω + spike (t - Y 0 ω)
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have he (t : ℝ) : X t =ᵐ[P] Y t := by
    have hex (q : ℚ) : ∀ᵐ ω ∂P, Y 0 ω ≠ t - (q : ℝ) := by
      rw [ae_iff]
      simp only [not_not]
      rw [hY.measure_eq (p := fun x => x = t - (q : ℝ)) (measurableSet_singleton _)]
      exact measure_singleton _
    filter_upwards [ae_all_iff.mpr hex] with ω hω
    have hn : t - Y 0 ω ∉ Set.range ((↑) : ℚ → ℝ) := by
      rintro ⟨q, hq⟩
      exact hω q (by linarith)
    exact (congrArg (Y t ω + ·) (Set.indicator_of_notMem hn (fun _ => (1 : ℝ)))).trans (add_zero _)
  refine ⟨X, hG.congr (fun t => (he t).symm), ?_, he, ?_, ?_⟩
  · intro t
    have hs : Measurable spike :=
      measurable_const.indicator (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet
    exact (hm t).add (hs.comp (measurable_const.sub (hm 0)))
  · intro ι _ s
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr (fun i => (he (s i) : ∀ᵐ ω ∂P, X (s i) ω = Y (s i) ω))] with ω hω
    exact funext hω
  · filter_upwards [hc] with ω hω
    intro t ht
    have hs : ContinuousAt (fun u => spike (u - Y 0 ω)) t := by
      simpa only [Pi.sub_def, X, add_sub_cancel_left] using ht.sub (hω.continuousAt (x := t))
    have hg : ContinuousAt (fun u => u + Y 0 ω) (t - Y 0 ω) :=
      continuousAt_id.add continuousAt_const
    have hcomp := hs.comp_of_eq hg (sub_add_cancel t (Y 0 ω))
    apply spike_discontinuous (t - Y 0 ω)
    simpa only [Function.comp_def, add_sub_cancel_right] using hcomp
