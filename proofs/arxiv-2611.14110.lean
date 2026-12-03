import OMAStatements.S_arxiv_2611_14110

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' hnd hnd'
  refine ⟨fun a b v h => ?_, fun Φ h2 h3 => ?_⟩
  · have := hnd (v - a * b) (fun c => by rw [sub_mul, map_sub, h c, sub_self])
    exact sub_eq_zero.1 this
  · have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := by
      intro a b
      refine sub_eq_zero.1 (hnd' _ (fun c' => ?_))
      obtain ⟨c, rfl⟩ := Φ.surjective c'
      rw [sub_mul, map_sub, h2, h3, sub_self]
    refine ⟨hmul, ?_⟩
    have hone : ∀ y, Φ 1 * y = y := by
      intro y
      obtain ⟨a, rfl⟩ := Φ.surjective y
      rw [← hmul, one_mul]
    simpa using hone 1
