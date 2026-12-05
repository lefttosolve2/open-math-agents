import OMAStatements.S_mo_159093
import Mathlib

/-!
# Proof for MathOverflow 159093

If a sequence of functions `fs n` is `K`-Lipschitz on `[0, 1]` with `fs n 0 = 0` and converges
pointwise on `[0, 1]` to `f`, then passing to the limit in `dist (fs n x) (fs n y) ≤ K * dist x y`
and in `fs n 0 = 0` shows that `f` is `K`-Lipschitz on `[0, 1]` and satisfies `f 0 = 0`.
-/

/-- Proof of `OMA.S_mo_159093.main`: pointwise convergence on `[0, 1]` preserves
`K`-Lipschitz continuity on `[0, 1]` and vanishing at `0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f hfs htend
  refine ⟨lipschitzOnWith_iff_dist_le_mul.mpr ?_, ?_⟩
  · intro x hx y hy
    have hx' : Filter.Tendsto (fun n => fs n x) Filter.atTop (nhds (f x)) := htend x hx
    have hy' : Filter.Tendsto (fun n => fs n y) Filter.atTop (nhds (f y)) := htend y hy
    have hdist : Filter.Tendsto (fun n => dist (fs n x) (fs n y)) Filter.atTop
        (nhds (dist (f x) (f y))) := hx'.dist hy'
    exact le_of_tendsto hdist (Filter.Eventually.of_forall fun n =>
      lipschitzOnWith_iff_dist_le_mul.mp (hfs n).1 x hx y hy)
  · have h0 : Filter.Tendsto (fun n => fs n 0) Filter.atTop (nhds (f 0)) :=
      htend 0 ⟨le_rfl, zero_le_one⟩
    have hzero : (fun n => fs n 0) = fun _ => (0 : ℝ) := funext fun n => (hfs n).2
    rw [hzero] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
