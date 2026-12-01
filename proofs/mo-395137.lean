import OMAStatements.S_mo_395137
import Mathlib

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u hterm _ ht hxx hpos hpde
  have hx : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hloc : u 1 =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with x hx'
    exact hterm x hx'
  have hz : deriv (deriv (u 1)) 0 = 0 := by
    simpa using hloc.deriv.deriv_eq
  let v := fun t : ℝ => deriv (fun s => u s 0) t
  let k := fun t : ℝ => deriv (deriv (u t)) 0
  have heq : EqOn (fun t => Real.exp (2 * v t)) (fun t => -k t) (Ioo 0 1) := by
    intro t ht'
    change Real.exp (2 * deriv (fun s => u s 0) t) = -k t
    rw [hpde t ht' 0 hx, Real.exp_log (hpos t ht' 0 hx)]
  have hcl := heq.closure (Real.continuous_exp.comp (continuous_const.mul ht)) hxx.neg
  have hone : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  have h : Real.exp (2 * v 1) = -k 1 := hcl hone
  change k 1 = 0 at hz
  rw [hz, neg_zero] at h
  exact (Real.exp_pos _).ne' h
