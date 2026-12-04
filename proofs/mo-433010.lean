import OMAStatements.S_mo_433010

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _ chars
  have hset : chars = {g : A → ZMod 2 | ∀ a b, g (a + b) = g a + g b ∧ g (a * b) = g a * g b} := by
    ext g
    constructor
    · rintro ⟨f, rfl⟩ a b
      exact ⟨map_add f a b, map_mul f a b⟩
    · intro hg
      refine ⟨{ toFun := g
                map_mul' := fun a b => (hg a b).2
                map_zero' := ?_
                map_add' := fun a b => (hg a b).1 }, rfl⟩
      have h := (hg 0 0).1
      rw [add_zero] at h
      linear_combination -h
  have hc : ∀ a b : A, IsClosed {g : A → ZMod 2 | g (a + b) = g a + g b ∧ g (a * b) = g a * g b} := by
    intro a b
    have hcont : Continuous fun g : A → ZMod 2 => (g (a + b), g a, g b, g (a * b)) := by fun_prop
    exact (isClosed_discrete
      {t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 | t.1 = t.2.1 + t.2.2.1 ∧ t.2.2.2 = t.2.1 * t.2.2.1}).preimage
      hcont
  have hcl : IsClosed chars := by
    rw [hset]
    have e : {g : A → ZMod 2 | ∀ a b, g (a + b) = g a + g b ∧ g (a * b) = g a * g b} =
        ⋂ a, ⋂ b, {g : A → ZMod 2 | g (a + b) = g a + g b ∧ g (a * b) = g a * g b} := by
      ext g
      simp
    rw [e]
    exact isClosed_iInter fun a => isClosed_iInter fun b => hc a b
  refine ⟨hcl, hcl.isCompact, ?_⟩
  intro f g h
  ext a
  have ha : f a = 0 ↔ g a = 0 := by
    have := congrArg (fun S : Set A => a ∈ S) h
    simpa using this
  have hf : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases hfa : f a = 0
  · rw [hfa, ha.1 hfa]
  · rw [hf _ hfa, hf _ (fun hg => hfa (ha.2 hg))]
