import OMAStatements.S_mo_159093
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas

open Filter
open scoped Topology
namespace D7Lipschitz

theorem whole : type_of% @OMA.S_mo_159093.main := by
  intro K fs f hfs hlim
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact le_of_tendsto ((hlim x hx).dist (hlim y hy))
      (Eventually.of_forall (fun n => (hfs n).1.dist_le_mul x hx y hy))
  · have h0 := hlim 0 ⟨le_rfl, zero_le_one⟩
    have heq : (fun n => fs n 0) = (fun _ : ℕ => (0 : ℝ)) :=
      funext (fun n => (hfs n).2)
    rw [heq] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds

end D7Lipschitz

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := D7Lipschitz.whole
