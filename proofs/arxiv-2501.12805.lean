import OMAStatements.S_arxiv_2501_12805
import Mathlib

open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12805.main := by
  intro d _ φ hφ hsupp E _ p q s hp hpq _ _
  have han : AnalyticOnNhd ℝ φ Set.univ := fun x _ => hφ.contDiffAt.analyticAt
  have hev : φ =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    have hmem : (0 : ℝ) ∉ tsupport φ := fun h => by
      have := (hsupp h).1
      norm_num at this
    exact notMem_tsupport_iff_eventuallyEq.mp hmem
  have h0 : ∀ x, φ x = 0 := fun x =>
    han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (Set.mem_univ (0 : ℝ)) hev (Set.mem_univ x)
  have h1 : ∀ (j : ℕ) (t : ℝ) (f : OMA.S_arxiv_2501_12805.Space d → ℂ),
      OMA.S_arxiv_2501_12805.localizedHalfWave φ j t f = 0 := by
    intro j t f
    funext x
    simp [OMA.S_arxiv_2501_12805.localizedHalfWave, h0]
  have hq : 0 < q := by linarith
  refine ⟨1, one_pos, fun j _ F _ f => ?_⟩
  have h2 : (∑ t ∈ F, ENNReal.rpow
      (eLpNorm (OMA.S_arxiv_2501_12805.localizedHalfWave φ j t f)
        (ENNReal.ofReal q) volume) q) = 0 :=
    Finset.sum_eq_zero fun t _ => by
      rw [h1, eLpNorm_zero]
      exact ENNReal.zero_rpow_of_pos hq
  have h3 : ENNReal.rpow 0 (1 / q) = 0 :=
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)
  rw [h2, h3]
  exact bot_le
