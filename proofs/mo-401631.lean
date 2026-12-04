import OMAStatements.S_mo_401631
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hv0 : v 0 = 1 := by
    simp [v]
  have htend : Filter.Tendsto v (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (1/2:ℝ)) := by
    have hev : (fun _ : ℝ => (1/2:ℝ)) =ᶠ[nhdsWithin (0:ℝ) (Set.Ioi 0)] v := by
      have hmem : Set.Ioo (0:ℝ) Real.pi ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT Real.pi_pos
      filter_upwards [hmem] with x hx
      have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      simp only [v, if_pos hs]
      norm_num
    exact Filter.Tendsto.congr' hev tendsto_const_nhds
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, hv0, htend, ?_⟩
  intro hc
  have h1 : Filter.Tendsto v (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (v 0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_nhds_unique h1 htend
  rw [hv0] at h2
  norm_num at h2
