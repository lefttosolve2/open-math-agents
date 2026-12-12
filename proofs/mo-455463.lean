import OMAStatements.S_mo_455463
import Mathlib

open OMA.S_mo_455463 MeasureTheory Set Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455463.main) := by
  have sol (u : Space → ℝ) (hu : MemLp u 6 volume) : IsWeakSolution 0 u := by
    refine ⟨hu, fun _ => 0, fun _ => MemLp.zero, fun φ hf hc => ?_⟩
    obtain ⟨z, hz⟩ : (tsupport φ)ᶜ.Nonempty :=
      nonempty_compl.mpr fun h => noncompact_univ Space (h ▸ hc)
    have hφ : φ = 0 := funext fun x =>
      hf.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ z) (notMem_tsupport_iff_eventuallyEq.mp hz) (mem_univ x)
    subst φ
    simp [partialDeriv]
  intro h
  let b : ContDiffBump (0 : Space) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have he := h 0 (fun x => b x) 0 MemLp.zero
    (sol _ (b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport)) (sol _ MemLp.zero)
  have hz := congrFun (Measure.eq_of_ae_eq he b.continuous continuous_zero) (0 : Space)
  exact one_ne_zero ((b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)).symm.trans hz)
