import OMAStatements.S_mo_63949

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hpx
  have hloc : ∀ z, p < z → deriv (fun z : ℝ => |z - p|) z = 1 := by
    intro z hz
    have : (fun w : ℝ => |w - p|) =ᶠ[nhds z] fun w => w - p := by
      filter_upwards [lt_mem_nhds hz] with w hw
      rw [abs_of_pos (sub_pos.mpr hw)]
    rw [this.deriv_eq]
    simp
  refine ⟨hloc x hpx, ?_⟩
  have : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hpx] with w hw
    exact hloc w hw
  rw [this.deriv_eq]
  simp
