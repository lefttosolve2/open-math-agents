import OMAStatements.S_mo_235107

theorem OMA.solution : type_of% @OMA.S_mo_235107.main := by
  intro P R M _ _ _ _ line H _ germ hinj h0 u n hn h
  apply hinj
  rw [h0]
  funext p
  have key : ∀ k : ℕ, (germ u p ^ k) ((line p).symm 1)
      = (line p (germ u p ((line p).symm 1))) ^ k • (line p).symm 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply]
      have h1 : germ u p ((line p).symm 1)
          = line p (germ u p ((line p).symm 1)) • (line p).symm 1 := by
        apply (line p).injective
        simp
      rw [h1, map_smul, ih, smul_smul, ← h1, pow_succ']
  have hr : line p (germ u p ((line p).symm 1)) = 0 := by
    apply IsNilpotent.eq_zero
    refine ⟨n, ?_⟩
    have h2 := key n
    rw [h p] at h2
    have h3 := congrArg (line p) h2
    simpa using h3.symm
  ext m
  have h4 : m = line p m • (line p).symm 1 := by
    apply (line p).injective
    simp
  rw [h4, map_smul]
  have h5 : germ u p ((line p).symm 1) = 0 := by
    apply (line p).injective
    simpa using hr
  simp [h5]
