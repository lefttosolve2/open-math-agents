import OMAStatements.S_mo_314857
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hu hom x
  have hlim : Filter.Tendsto (fun c : ℝ => c • u (c • x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((0:ℝ) • u 0)) := by
    apply Filter.Tendsto.smul
    · exact Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    · have h1 : Filter.Tendsto (fun c : ℝ => c • x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have : Filter.Tendsto (fun c : ℝ => c • x) (nhds 0) (nhds ((0:ℝ) • x)) :=
          Filter.tendsto_id.smul tendsto_const_nhds
        rw [zero_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact hu.tendsto.comp h1
  have heq : ∀ c ∈ Set.Ioi (0:ℝ), u x = c • u (c • x) := by
    intro c hc
    rw [hom c hc x, smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
  have hlim2 : Filter.Tendsto (fun c : ℝ => c • u (c • x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (u x)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall heq)
  rw [zero_smul] at hlim
  exact tendsto_nhds_unique hlim2 hlim
