import OMAStatements.S_mo_63949

namespace OMA.P_mo_63949

theorem solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hpx
  have hderiv_on : ∀ y : ℝ, p < y → deriv (fun z : ℝ => |z - p|) y = 1 := by
    intro y hpy
    have hev : (fun z : ℝ => |z - p|) =ᶠ[nhds y] fun z => z - p := by
      filter_upwards [isOpen_Ioi.mem_nhds hpy] with z hz
      exact abs_of_pos (sub_pos.mpr hz)
    rw [hev.deriv_eq]
    exact ((hasDerivAt_id y).sub_const p).deriv
  refine ⟨hderiv_on x hpx, ?_⟩
  have hev2 : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hpx] with y hy
    exact hderiv_on y hy
  rw [hev2.deriv_eq]
  exact deriv_const x (1 : ℝ)

end OMA.P_mo_63949

theorem OMA.solution : type_of% @OMA.S_mo_63949.main :=
  OMA.P_mo_63949.solution
