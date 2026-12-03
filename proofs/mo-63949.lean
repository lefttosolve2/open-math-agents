import OMAStatements.S_mo_63949
import Mathlib

open Filter
open scoped Topology

private lemma firstDer {p x : ℝ} (h : p < x) : deriv (fun z : ℝ => |z-p|) x = 1 := by
  have he : (fun z : ℝ => |z-p|) =ᶠ[𝓝 x] (fun z => z-p) := by
    filter_upwards [Ioi_mem_nhds h] with z hz
    exact abs_of_pos (sub_pos.mpr hz)
  rw [he.deriv_eq]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x h
  refine ⟨firstDer h, ?_⟩
  have he : deriv (fun z : ℝ => |z-p|) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds h] with z hz
    exact firstDer hz
  rw [he.deriv_eq]
  simp
