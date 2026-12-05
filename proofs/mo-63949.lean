import OMAStatements.S_mo_63949
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hx
  have h1 : ∀ y, p < y → deriv (fun z : ℝ => |z - p|) y = 1 := by
    intro y hy
    have : (fun z : ℝ => |z - p|) =ᶠ[nhds y] (fun z => z - p) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      exact abs_of_pos (by linarith)
    rw [this.deriv_eq]
    simp
  refine ⟨h1 x hx, ?_⟩
  have : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact h1 y hy
  rw [this.deriv_eq]
  simp
