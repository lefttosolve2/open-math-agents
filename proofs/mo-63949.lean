import OMAStatements.S_mo_63949

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hpx
  have hev : (fun z : ℝ => |z - p|) =ᶠ[nhds x] (fun z : ℝ => z - p) := by
    filter_upwards [isOpen_Ioi.mem_nhds hpx] with z hz
    exact abs_of_pos (sub_pos.mpr hz)
  have hd : ∀ z : ℝ, p < z → deriv (fun y : ℝ => |y - p|) z = 1 := by
    intro z hz
    have hevz : (fun y : ℝ => |y - p|) =ᶠ[nhds z] (fun y : ℝ => y - p) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy
      exact abs_of_pos (sub_pos.mpr hy)
    rw [hevz.deriv_eq]
    have h1 : HasDerivAt (fun y : ℝ => y - p) 1 z := by
      simpa using (hasDerivAt_id z).sub_const p
    exact h1.deriv
  refine ⟨hd x hpx, ?_⟩
  have hev2 : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hpx] with z hz
    exact hd z hz
  rw [hev2.deriv_eq, deriv_const]
