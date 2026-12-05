import OMAStatements.S_mo_395977
import Mathlib

/-!
The compact-convergence uniformity of `C(X, Y)` has the countable basis indexed by `(n, m)`:
the pairs of maps that are `1 / (m + 1)`-close on `K n`. Indeed closeness (non-strict) on
`K n` passes to its closure, which contains any given compact set for a suitable `n`.
So the uniformity is countably generated, the space is first countable, hence sequential.
-/

theorem OMA.solution : type_of% @OMA.S_mo_395977.main := by
  intro X Y _ _ hK
  obtain ⟨K, hKc, hKL⟩ := hK
  have hb : (uniformity C(X, Y)).HasBasis (fun _ : ℕ × ℕ => True)
      (fun nm => {fg : C(X, Y) × C(X, Y) |
        ∀ x ∈ K nm.1, dist (fg.1 x) (fg.2 x) < 1 / ((nm.2 : ℝ) + 1)}) := by
    refine ContinuousMap.hasBasis_compactConvergenceUniformity.to_hasBasis ?_ ?_
    · rintro ⟨L, V⟩ ⟨hL, hV⟩
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
      obtain ⟨n, hn⟩ := hKL L hL
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine ⟨(n, m), trivial, ?_⟩
      intro fg hfg x hx
      have hcl : IsClosed {x | dist (fg.1 x) (fg.2 x) ≤ 1 / ((m : ℝ) + 1)} :=
        isClosed_le (fg.1.continuous.dist fg.2.continuous) continuous_const
      have hsub : K n ⊆ {x | dist (fg.1 x) (fg.2 x) ≤ 1 / ((m : ℝ) + 1)} :=
        fun z hz => (hfg z hz).le
      have hx' : dist (fg.1 x) (fg.2 x) ≤ 1 / ((m : ℝ) + 1) :=
        closure_minimal hsub hcl (hn hx)
      exact hεV (lt_of_le_of_lt hx' hm)
    · rintro ⟨n, m⟩ -
      refine ⟨(K n, {p | dist p.1 p.2 < 1 / ((m : ℝ) + 1)}),
        ⟨hKc n, Metric.dist_mem_uniformity (by positivity)⟩, ?_⟩
      intro fg hfg x hx
      exact hfg x hx
  have hcg : (uniformity C(X, Y)).IsCountablyGenerated := hb.isCountablyGenerated
  exact inferInstance
