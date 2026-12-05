import OMAStatements.S_mo_455463
open OMA.S_mo_455463
open MeasureTheory
namespace OMAAux_S_mo_455463
open MeasureTheory
theorem main_aux : ¬ (∀ f u v : Space → ℝ, MemLp f 2 volume →
      IsWeakSolution f u → IsWeakSolution f v → u =ᵐ[volume] v) := by
  intro H
  have hzero : ∀ φ : Space → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → φ = 0 := by
    intro φ hφ hc
    have ha : AnalyticOnNhd ℝ φ Set.univ := by
      intro x _
      exact hφ.contDiffAt.analyticAt
    obtain ⟨z, hz⟩ : ∃ z : Space, z ∉ tsupport φ := by
      by_contra h
      push Not at h
      have : (Set.univ : Set Space) ⊆ tsupport φ := fun x _ => h x
      exact NoncompactSpace.noncompact_univ (hc.of_isClosed_subset isClosed_univ this)
    have h0 : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
    have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) h0
    funext x
    exact this (Set.mem_univ x)
  have hsol : ∀ u : Space → ℝ, MemLp u 6 volume → IsWeakSolution 0 u := by
    intro u hu
    refine ⟨hu, fun _ => 0, fun _ => MemLp.zero, fun φ hφ hc => ?_⟩
    have := hzero φ hφ hc
    subst this
    have hp : ∀ i x, partialDeriv i (0 : Space → ℝ) x = 0 := by
      intro i x
      simp [partialDeriv]
    refine ⟨fun i => ?_, ?_⟩
    · simp [hp]
    · simp [hp]
  let v : Space → ℝ := (Metric.ball (0:Space) 1).indicator (fun _ => (1:ℝ))
  have hv : MemLp v 6 volume :=
    memLp_indicator_const 6 measurableSet_ball (1:ℝ) (Or.inr measure_ball_lt_top.ne)
  have h := H 0 0 v MemLp.zero (hsol 0 MemLp.zero) (hsol v hv)
  have h1 : ∀ᵐ x ∂(volume : Measure Space), x ∉ Metric.ball (0:Space) 1 := by
    filter_upwards [h] with x hx hmem
    simp [v, Set.indicator_of_mem hmem] at hx
  have h2 := ae_iff.1 h1
  simp only [not_not, Set.setOf_mem_eq] at h2
  exact (Metric.measure_ball_pos (volume : Measure Space) (0:Space) one_pos).ne' h2
end OMAAux_S_mo_455463

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455463.main) := by exact @OMAAux_S_mo_455463.main_aux
