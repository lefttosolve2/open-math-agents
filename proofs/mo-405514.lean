import OMAStatements.S_mo_405514
import Mathlib

open Filter Metric Set
open scoped Topology

namespace OMA.P405514

lemma sa : AnalyticAt ℂ (fun z : ℂ => z ^ 2) 1 := by fun_prop

lemma sd : deriv (fun z : ℂ => z ^ 2) 1 ≠ 0 := by
  rw [deriv_pow_field]
  norm_num

noncomputable def e : OpenPartialHomeomorph ℂ ℂ :=
  (sa.hasStrictDerivAt.hasStrictFDerivAt_equiv sd).toOpenPartialHomeomorph _

lemma e_coe : (e : ℂ → ℂ) = fun z => z ^ 2 := rfl

lemma one_mem : (1 : ℂ) ∈ e.source :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

lemma e_inv_analytic : AnalyticAt ℂ (fun w => e.symm w) (e 1) :=
  sa.analyticAt_localInverse sd

end OMA.P405514

open OMA.P405514 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405514.main) := by
  intro H
  obtain ⟨U, ε, Φ, hU, hKU, hε, hΦ, hΦ0, hloc⟩ := H (closedBall 0 1) (isCompact_closedBall 0 1) 1
    (by simp) e one_mem (by rw [e_coe]; exact sa) e_inv_analytic 1
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open hU hKU
  have hDU : ball (0:ℂ) ε ×ˢ ball (0:ℂ) (δ + 1) ⊆ ball 0 ε ×ˢ U :=
    prod_mono le_rfl ((thickening_closedBall hδ zero_le_one 0).symm.subset.trans hδU)
  have htgt : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0:ℂ), (1:ℂ)), e p.2 + p.1 * 1 ∈ e.target := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => e p.2 + p.1 * 1) ((0:ℂ), (1:ℂ)) := by
      simp only [e_coe]; fun_prop
    exact hc.eventually_mem (e.open_target.mem_nhds (by simpa using e.map_source one_mem))
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (f := fun p => Φ p ^ 2) (g := fun p : ℂ × ℂ => p.2 ^ 2 + p.1)
    (fun p hp => (hΦ p (hDU hp)).pow 2)
    (fun p _ => (analyticAt_snd.pow 2).add analyticAt_fst)
    (((convex_ball (0:ℂ) ε).prod (convex_ball (0:ℂ) (δ + 1))).isPreconnected)
    (show ((0:ℂ), (1:ℂ)) ∈ ball (0:ℂ) ε ×ˢ ball (0:ℂ) (δ + 1) from
      ⟨mem_ball_self hε, by simp [hδ]⟩)
    (by
      filter_upwards [hloc, htgt] with p hp ht
      rw [hp]
      exact (e.right_inv ht).trans (by simp [e_coe]))
  have hφ0 : Φ (0, 0) = 0 := hΦ0 0 (hKU (by simp))
  have hφan : AnalyticAt ℂ (fun t : ℂ => Φ (t, 0)) 0 :=
    (hΦ (0, 0) ⟨mem_ball_self hε, hKU (by simp)⟩).comp (f := fun t : ℂ => (t, (0:ℂ))) (analyticAt_id.prod analyticAt_const)
  have hsq : (fun t : ℂ => Φ (t, 0) ^ 2) =ᶠ[𝓝 (0:ℂ)] fun t => t := by
    filter_upwards [ball_mem_nhds (0:ℂ) hε] with t ht
    simpa using heq (show (t, (0:ℂ)) ∈ ball (0:ℂ) ε ×ˢ ball (0:ℂ) (δ + 1) from
      ⟨ht, mem_ball_self (by linarith)⟩)
  have := (hφan.differentiableAt.hasDerivAt.pow 2).unique
    ((hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq hsq)
  simp [hφ0] at this
