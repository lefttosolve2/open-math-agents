import OMAStatements.S_mo_405514
import Mathlib

open Filter Metric Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405514.main) := by
  intro hmain
  have hfa : AnalyticAt ℂ (fun z : ℂ => z ^ 2) 1 := by fun_prop
  have hd : deriv (fun z : ℂ => z ^ 2) 1 ≠ 0 := by
    rw [(hasDerivAt_pow 2 (1 : ℂ)).deriv]
    norm_num
  let e : OpenPartialHomeomorph ℂ ℂ :=
    (hfa.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph (fun z : ℂ => z ^ 2)
  have he_coe : ∀ z : ℂ, e z = z ^ 2 := fun z => rfl
  have he1 : (1 : ℂ) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hinv : AnalyticAt ℂ (fun w => e.symm w) (e 1) := hfa.analyticAt_localInverse hd
  obtain ⟨U, ε, Φ, hU, hKU, hε, hΦ, hΦ0, hev⟩ :=
    hmain (Metric.closedBall 0 2) (isCompact_closedBall 0 2) 1
      (by norm_num [Metric.mem_closedBall]) e he1 hfa hinv 1
  have h1 : (fun tz : ℂ × ℂ => Φ tz ^ 2) =ᶠ[nhds ((0 : ℂ), (1 : ℂ))]
      (fun tz => tz.2 ^ 2 + tz.1) := by
    have hcont : ContinuousAt (fun tz : ℂ × ℂ => tz.2 ^ 2 + tz.1) ((0 : ℂ), (1 : ℂ)) := by
      fun_prop
    have htgt : e.target ∈ nhds ((fun tz : ℂ × ℂ => tz.2 ^ 2 + tz.1) ((0 : ℂ), (1 : ℂ))) := by
      have h0 : (fun tz : ℂ × ℂ => tz.2 ^ 2 + tz.1) ((0 : ℂ), (1 : ℂ)) = e 1 := by
        simp [he_coe]
      rw [h0]
      exact e.open_target.mem_nhds (e.map_source he1)
    filter_upwards [hev, hcont htgt] with tz h1 h2
    have h3 : e (e.symm (tz.2 ^ 2 + tz.1)) = tz.2 ^ 2 + tz.1 := e.right_inv h2
    rw [he_coe] at h3
    simp only [he_coe, mul_one] at h1
    show Φ tz ^ 2 = tz.2 ^ 2 + tz.1
    rw [h1, h3]
  have hW : Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2 ⊆ Metric.ball (0 : ℂ) ε ×ˢ U :=
    Set.prod_mono subset_rfl (Metric.ball_subset_closedBall.trans hKU)
  have hA1 : AnalyticOnNhd ℂ (fun tz : ℂ × ℂ => Φ tz ^ 2)
      (Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2) := by
    intro x hx
    have hx' := hΦ x (hW hx)
    fun_prop
  have hA2 : AnalyticOnNhd ℂ (fun tz : ℂ × ℂ => tz.2 ^ 2 + tz.1)
      (Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2) := by
    intro x _
    exact (analyticAt_snd.pow 2).add analyticAt_fst
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2) :=
    ((convex_ball (0 : ℂ) ε).prod (convex_ball (0 : ℂ) 2)).isPreconnected
  have hmem : ((0 : ℂ), (1 : ℂ)) ∈ Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2 :=
    ⟨Metric.mem_ball_self hε, by norm_num [Metric.mem_ball]⟩
  have heq := hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hpre hmem h1
  have hsq : ∀ t ∈ Metric.ball (0 : ℂ) ε, Φ (t, 0) ^ 2 = t := by
    intro t ht
    have h4 := heq (⟨ht, Metric.mem_ball_self (by norm_num)⟩ :
      (t, (0 : ℂ)) ∈ Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2)
    simpa using h4
  have hΦ00 : Φ (0, 0) = 0 := by
    have h5 := hsq 0 (Metric.mem_ball_self hε)
    simpa using h5
  have hΦd : DifferentiableAt ℂ Φ ((0 : ℂ), (0 : ℂ)) :=
    (hΦ _ (hW ⟨Metric.mem_ball_self hε, Metric.mem_ball_self (by norm_num)⟩)).differentiableAt
  have hdiff : DifferentiableAt ℂ (fun t : ℂ => Φ (t, 0)) 0 :=
    DifferentiableAt.comp (f := fun t : ℂ => (t, (0 : ℂ))) (g := Φ) (0 : ℂ) hΦd (by fun_prop)
  have hD2 := hdiff.hasDerivAt.fun_pow 2
  have hD3 : HasDerivAt (fun t : ℂ => Φ (t, 0) ^ 2) 1 0 := by
    have h6 : (fun t : ℂ => Φ (t, 0) ^ 2) =ᶠ[nhds 0] fun t => t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with t ht using hsq t ht
    exact (hasDerivAt_id' (0 : ℂ)).congr_of_eventuallyEq h6
  have h7 := hD2.unique hD3
  rw [hΦ00] at h7
  simp at h7
