import OMAStatements.S_mo_395977

open Set Filter
open scoped Uniformity

theorem OMA.solution : type_of% @OMA.S_mo_395977.main := by
  intro X Y _ _ ⟨K, hK_comp, hK_cof⟩
  let U : ℕ × ℕ → Set (C(X, Y) × C(X, Y)) := fun p =>
    { fg : C(X, Y) × C(X, Y) | ∀ x ∈ K p.1, dist (fg.1 x) (fg.2 x) < 1 / ((p.2 : ℝ) + 1) }
  have hbasis : (𝓤 C(X, Y)).HasBasis (fun _ : ℕ × ℕ => True) U := by
    refine ⟨fun E => ?_⟩
    rw [ContinuousMap.mem_compactConvergence_entourage_iff]
    constructor
    · rintro ⟨L, V, hL_comp, hV_mem, hsub⟩
      obtain ⟨ε, hε_pos, hV_sub⟩ := Metric.mem_uniformity_dist.mp hV_mem
      obtain ⟨n, hLn⟩ := hK_cof L hL_comp
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε_pos)
      refine ⟨(n, m), trivial, fun fg hfg => hsub fun x hxL => hV_sub ?_⟩
      have hclosed : IsClosed { z : X | dist (fg.1 z) (fg.2 z) ≤ 1 / ((m : ℝ) + 1) } :=
        isClosed_le (fg.1.continuous.dist fg.2.continuous) continuous_const
      have hKsub : K n ⊆ { z : X | dist (fg.1 z) (fg.2 z) ≤ 1 / ((m : ℝ) + 1) } :=
        fun z hz => le_of_lt (hfg z hz)
      have hle : dist (fg.1 x) (fg.2 x) ≤ 1 / ((m : ℝ) + 1) :=
        closure_minimal hKsub hclosed (hLn hxL)
      linarith
    · rintro ⟨⟨n, m⟩, -, hsub⟩
      refine ⟨K n, { p : Y × Y | dist p.1 p.2 < 1 / ((m : ℝ) + 1) }, hK_comp n, ?_, hsub⟩
      exact Metric.mem_uniformity_dist.mpr ⟨1 / ((m : ℝ) + 1), by positivity, fun _ _ h => h⟩
  have : (𝓤 C(X, Y)).IsCountablyGenerated := hbasis.isCountablyGenerated
  infer_instance
