import OMAStatements.S_mo_401631

namespace OMA.P_mo_401631

open Filter Set
open scoped Topology

theorem solution : type_of% @OMA.S_mo_401631.main := by
  dsimp only
  let v : ℝ → ℝ := fun x => 1 / (1 + if 0 < Real.sin x then 1 else 0)
  have htend : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hev : v =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 / 2 : ℝ) := by
      have hmem : Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT Real.pi_pos
      filter_upwards [hmem] with x hx
      have hpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      simp only [v, if_pos hpos]
      norm_num
    exact tendsto_const_nhds.congr' hev.symm
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, by simp [v], htend, ?_⟩
  intro hcont
  have h1 : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hv0 : v 0 = 1 := by simp [v]
  rw [hv0] at h1
  have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique htend h1
  norm_num at heq

end OMA.P_mo_401631

theorem OMA.solution : type_of% @OMA.S_mo_401631.main :=
  OMA.P_mo_401631.solution
