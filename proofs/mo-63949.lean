import OMAStatements.S_mo_63949
import Mathlib

/-!
# Degenerate distance Hessians on the real line

Proves `OMA.S_mo_63949.main`:
For `p < x`, on the open neighborhood `Set.Ioi p` of `x`, `fun z : ℝ => |z - p|`
agrees with `fun z : ℝ => z - p`, giving first derivative `1` near `x` and hence
second derivative `0` at `x`.
-/

open OMA.S_mo_63949

namespace OMA.P_mo_63949

open Filter Set
open scoped Topology

private lemma abs_sub_eventuallyEq {p x : ℝ} (hpx : p < x) :
    (fun z : ℝ => |z - p|) =ᶠ[𝓝 x] (fun z : ℝ => z - p) := by
  have hmem : Ioi p ∈ 𝓝 x := isOpen_Ioi.mem_nhds hpx
  filter_upwards [hmem] with z hz
  exact abs_of_pos (sub_pos.mpr hz)

private lemma deriv_abs_sub_eventuallyEq {p x : ℝ} (hpx : p < x) :
    deriv (fun z : ℝ => |z - p|) =ᶠ[𝓝 x] (fun _ : ℝ => (1 : ℝ)) := by
  have hmem : Ioi p ∈ 𝓝 x := isOpen_Ioi.mem_nhds hpx
  filter_upwards [hmem] with z hz
  have heq : (fun w : ℝ => |w - p|) =ᶠ[𝓝 z] (fun w : ℝ => w - p) :=
    abs_sub_eventuallyEq hz
  have h1 : HasDerivAt (fun w : ℝ => w - p) 1 z :=
    ((hasDerivAt_id z).sub (hasDerivAt_const z p)).congr_deriv (sub_zero 1)
  exact (h1.congr_of_eventuallyEq heq).deriv

end OMA.P_mo_63949

open OMA.S_mo_63949 OMA.P_mo_63949

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hpx
  refine ⟨?_, ?_⟩
  · have heq := abs_sub_eventuallyEq hpx
    have h1 : HasDerivAt (fun z : ℝ => z - p) 1 x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x p)).congr_deriv (sub_zero 1)
    exact (h1.congr_of_eventuallyEq heq).deriv
  · have hder := deriv_abs_sub_eventuallyEq hpx
    exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hder).deriv
