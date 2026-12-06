import OMAStatements.S_arxiv_2611_14110

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' hε hε'
  constructor
  · intro a b v h
    have h0 : ∀ c : V, ε ((v - a * b) * c) = 0 := by
      intro c
      rw [sub_mul, map_sub, h c, sub_self]
    exact sub_eq_zero.mp (hε (v - a * b) h0)
  · intro Φ hT2 hT3
    have hmul : ∀ a b : V, Φ (a * b) = Φ a * Φ b := by
      intro a b
      refine sub_eq_zero.mp (hε' (Φ (a * b) - Φ a * Φ b) fun c' => ?_)
      have hc : Φ (Φ.symm c') = c' := Φ.apply_symm_apply c'
      rw [← hc, sub_mul, map_sub, hT2 (a * b) (Φ.symm c'), hT3 a b (Φ.symm c'), sub_self]
    refine ⟨hmul, ?_⟩
    calc Φ 1 = Φ 1 * 1 := (mul_one _).symm
      _ = Φ 1 * Φ (Φ.symm 1) := by rw [Φ.apply_symm_apply]
      _ = Φ (1 * Φ.symm 1) := (hmul 1 (Φ.symm 1)).symm
      _ = Φ (Φ.symm 1) := by rw [one_mul]
      _ = 1 := Φ.apply_symm_apply 1
