import OMAStatements.S_mo_458817
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have hF : ∀ t, F t = if t = 0 then 1 else 0 := by
    intro t
    simp only [F]
    rw [MeasureTheory.setIntegral_const]
    simp
  refine ⟨by rw [hF]; simp, ?_⟩
  intro hc
  have h1 := hc.tendsto
  rw [hF 0] at h1
  simp only [if_true] at h1
  have h2 : Filter.Tendsto F (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hF, if_neg (Set.mem_compl_singleton_iff.mp ht)]
  have h3 := h1.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have := tendsto_nhds_unique h3 h2
  norm_num at this
