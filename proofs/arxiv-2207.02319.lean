import OMAStatements.S_arxiv_2207_02319
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_02319.main := by
  intro Y _ _ ν η₁ η₂ ψ h1 h2 hψ heq
  constructor
  · apply Measure.support_subset_of_isClosed isClosed_closure
    have hm : Measurable (fun t => (t, ψ t)) := measurable_id.prodMk hψ
    rw [mem_ae_iff, Measure.map_apply hm
      isClosed_closure.measurableSet.compl]
    have hpre : (fun t => (t, ψ t)) ⁻¹' (closure (range fun t => (t, ψ t)))ᶜ = ∅ := by
      ext t
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact subset_closure (mem_range_self t)
    rw [hpre, measure_empty]
  · apply closure_minimal
    · rintro _ ⟨t, rfl⟩
      exact heq t
    · exact isClosed_eq (h1.comp continuous_fst) (h2.comp continuous_snd)
