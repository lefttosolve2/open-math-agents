import OMAStatements.S_mo_395977
import Mathlib
open Set Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_395977.main := by
  intro X Y _ _ h
  obtain ⟨K,hK,hco⟩ := h
  let B : ℕ × ℕ → Set (C(X,Y) × C(X,Y)) := fun ij =>
    {fg | ∀ x ∈ K ij.1, dist (fg.1 x) (fg.2 x) < 1 / ((ij.2 : ℝ) + 1)}
  have hb : (uniformity C(X,Y)).HasBasis (fun _ => True) B := by
    refine ContinuousMap.hasBasis_compactConvergenceUniformity.to_hasBasis ?_ ?_
    · rintro ⟨L,V⟩ ⟨hL,hV⟩
      obtain ⟨i,hi⟩ := hco L hL
      obtain ⟨ε,hε,hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hV
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
      refine ⟨(i,j), trivial, ?_⟩
      intro fg hfg x hx
      apply hsub
      change dist (fg.1 x) (fg.2 x) < ε
      have hc : IsClosed {z : X | dist (fg.1 z) (fg.2 z) ≤ 1 / ((j : ℝ) + 1)} :=
        isClosed_le (fg.1.continuous.dist fg.2.continuous) continuous_const
      exact lt_of_le_of_lt (closure_minimal (fun z hz => le_of_lt (hfg z hz)) hc (hi hx)) hj
    · intro ij _
      refine ⟨(K ij.1, {p : Y × Y | dist p.1 p.2 < 1 / ((ij.2 : ℝ) + 1)}), ⟨hK _, ?_⟩, Subset.rfl⟩
      exact Metric.uniformity_basis_dist_inv_nat_succ.mem_of_mem trivial
  letI := hb.isCountablyGenerated
  letI := UniformSpace.firstCountableTopology C(X,Y)
  infer_instance
