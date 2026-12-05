import OMAStatements.S_mo_146533

open OMA.S_mo_146533

theorem OMA.solution : type_of% @OMA.S_mo_146533.main := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold act shear
    fun_prop
  · intro p
    simp [act, shear]
  · intro g h p
    simp only [act, shear, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
    refine ⟨?_, trivial, ?_⟩ <;> ring
  · intro g
    simp [act, shear]
  · intro g hg p hp
    change p.1 = 0 at hp
    change g.1 + p.1 = 0
    simp [hg, hp]
  · rintro g ⟨_, ⟨p, hp, rfl⟩, h⟩
    change p.1 = 0 at hp
    change g.1 + p.1 = 0 at h
    simpa [hp] using h
  · refine ⟨Homeomorph.refl M, ?_, ?_, ?_⟩
    · intro t p
      simp [act, shear]
    · exact contDiff_id
    · exact contDiff_id
  · intro b
    have hquadratic : HasFDerivAt (fun p : N => b * p.1 ^ 2) (0 : N →L[ℝ] ℝ) 0 := by
      simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : N))).pow 2).const_mul b
    have hshear := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : N))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : N))).add hquadratic)
    change HasFDerivAt (shear b) _ _ at hshear
    simpa only [add_zero, ContinuousLinearMap.fst_prod_snd] using hshear.fderiv
  · rintro ⟨W, hW, hzero, hcover⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 hzero
    have hpos : 0 < ε / 2 := by positivity
    have hp : (0, (ε / 2, 0)) ∈ W := by
      apply hball
      simp [Metric.mem_ball, abs_of_pos hε, hε]
    obtain ⟨t, v, hfixed, heq⟩ := hcover _ hp
    have hv : v.2.1 = 0 := by
      simpa [act, shear] using congrArg (fun w : M => w.2.2) (hfixed 1)
    have : ε / 2 = 0 := by
      simpa [act, shear, hv] using congrArg (fun w : M => w.2.1) heq
    exact hpos.ne' this
