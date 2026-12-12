import OMAReductions.R_oeis_a197988_R1_H2_R1

-- Step oeis-a197988.R1.H2.R1.H1
-- Credit: @abulafia123

theorem OMA.solution : OMA.R_oeis_a197988_R1_H2_R1.H1 := by
  intro g hne hsq
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ i := by
    by_contra! h
    exact hne (Equiv.ext h)
  have inv : g (g i) = i := congrArg (fun p : Equiv.Perm (Fin 3) => p i) hsq
  -- The moved pair accounts for two points, so injectivity fixes the third.
  have hg : g = Equiv.swap i (g i) := by
    apply Equiv.ext
    intro j
    by_cases h : j = i
    · rw [h, Equiv.swap_apply_left]
    by_cases h' : j = g i
    · rw [h', Equiv.swap_apply_right, inv]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    have h₁ := g.injective.ne h
    have h₂ := g.injective.ne h'
    rw [inv] at h₂
    omega
  obtain ⟨k, hk⟩ := isConj_iff.mp
    (Equiv.Perm.isConj_swap (by decide : (0 : Fin 3) ≠ 1) hi.symm)
  exact ⟨k, hg.trans hk.symm⟩
