import OMAStatements.S_mo_429443
import Mathlib

/-!
The exponential is an open embedding of the real line, so the pulled back uniformity induces the
usual topology. The two uniformities differ: for small `δ` the points `log (δ / 2)` and
`log (δ / 2) - 1` have exponentials at distance less than `δ`, but they are at distance one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  dsimp only
  refine ⟨Real.isOpenEmbedding_exp.toIsEmbedding.toIsInducing.eq_induced.symm, fun heq => ?_⟩
  have hU : uniformity ℝ = Filter.comap (Prod.map Real.exp Real.exp) (uniformity ℝ) :=
    (congrArg (fun v : UniformSpace ℝ => @uniformity ℝ v) heq).symm
  have hV : {p : ℝ × ℝ | dist p.1 p.2 < 1} ∈ uniformity ℝ :=
    Metric.dist_mem_uniformity one_pos
  rw [hU, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_uniformity_dist.mp hW
  have hpos : 0 < δ / 2 := by positivity
  have hmem : ((Real.log (δ / 2), Real.log (δ / 2) - 1) : ℝ × ℝ) ∈
      Prod.map Real.exp Real.exp ⁻¹' W := by
    change (Real.exp (Real.log (δ / 2)), Real.exp (Real.log (δ / 2) - 1)) ∈ W
    apply hδW
    have h1 : 0 < Real.exp (Real.log (δ / 2) - 1) := Real.exp_pos _
    have h2 : Real.exp (Real.log (δ / 2) - 1) < Real.exp (Real.log (δ / 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_log hpos] at h2
    rw [Real.dist_eq, Real.exp_log hpos, abs_lt]
    constructor <;> linarith
  have h3 : dist (Real.log (δ / 2)) (Real.log (δ / 2) - 1) < 1 := hWV hmem
  rw [Real.dist_eq, sub_sub_cancel, abs_one] at h3
  exact lt_irrefl 1 h3
