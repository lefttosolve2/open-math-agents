import OMAStatements.S_mo_63949
import Mathlib

theorem OMA.helper_mo_63949 (p y : ℝ) (hy : p < y) :
    HasDerivAt (fun z : ℝ => |z - p|) 1 y := by
  have h1 : HasDerivAt (fun z : ℝ => z - p) 1 y := (hasDerivAt_id' y).sub_const p
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with z hz
  exact abs_of_pos (sub_pos.mpr hz)

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hx
  have hd : ∀ y, p < y → deriv (fun z : ℝ => |z - p|) y = 1 :=
    fun y hy => (OMA.helper_mo_63949 p y hy).deriv
  refine ⟨hd x hx, ?_⟩
  have he : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hd y hy
  rw [he.deriv_eq]
  exact deriv_const x 1
