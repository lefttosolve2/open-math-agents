import OMAStatements.S_mo_375812

open Complex Set

theorem OMA.solution : type_of% @OMA.S_mo_375812.main := by
  let g (z : ℂ) : ℂ := ⟨z.re, 2 * Real.arctan z.im⟩
  let f (z : ℂ) := Complex.exp (g z)
  let e := Complex.expOpenPartialHomeomorph
  have hsrc (z) : g z ∈ e.source := by
    change -Real.pi < 2 * Real.arctan z.im ∧ 2 * Real.arctan z.im < Real.pi
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan z.im, Real.arctan_lt_pi_div_two z.im]
  have hg : Function.Injective g := by
    intro x y h
    apply Complex.ext
    · have hr := congrArg Complex.re h
      exact hr
    · apply Real.arctan_injective
      have hi := congrArg Complex.im h
      change 2 * Real.arctan x.im = 2 * Real.arctan y.im at hi
      linarith
  have hr : range f = slitPlane := by
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      exact e.map_source (hsrc z)
    · intro z hz
      have ht : z ∈ e.target := hz
      have hs := e.map_target ht
      let w := e.symm z
      change -Real.pi < w.im ∧ w.im < Real.pi at hs
      have hm : w.im / 2 ∈ range Real.arctan := by
        rw [Real.range_arctan]
        constructor <;> linarith [hs.1, hs.2]
      obtain ⟨t, ht'⟩ := hm
      have heq : g ⟨w.re, t⟩ = w := by
        refine Complex.ext (by rfl) ?_
        change 2 * Real.arctan t = w.im
        linarith
      exact ⟨⟨w.re, t⟩, show e (g ⟨w.re, t⟩) = z by rw [heq]; exact e.right_inv ht⟩
  have hd : DenseRange f := by
    rw [DenseRange, hr]
    intro z
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hz : z ∈ slitPlane
    · exact ⟨z, hz, by simpa⟩
    · have hz' : z.im = 0 := by
        by_contra h
        exact hz (mem_slitPlane_iff.mpr (Or.inr h))
      let t : ℂ := ((ε / 2 : ℝ) : ℂ) * I
      refine ⟨z + t, mem_slitPlane_iff.mpr (Or.inr ?_), ?_⟩
      · simp [t, hz', hε.ne']
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith
  refine ⟨f, ?_, fun x y h => hg (e.injOn (hsrc x) (hsrc y) h), hd, hr, ?_⟩
  · exact continuous_exp.comp (by
      change Continuous (fun z : ℂ => Complex.equivRealProdCLM.symm
        (z.re, 2 * Real.arctan z.im))
      fun_prop)
  · intro hp
    have hc : IsClosed (range f) := by
      rw [← image_univ]
      exact hp.isClosedMap _ isClosed_univ
    have hzero : (0 : ℂ) ∈ range f := hc.closure_eq ▸ hd 0
    exact slitPlane_ne_zero (hr ▸ hzero) rfl
