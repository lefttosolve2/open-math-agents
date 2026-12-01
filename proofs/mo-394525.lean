import OMAStatements.S_mo_394525

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := by
  intro X G K _ _ _ _
  classical
  let f : X → Quotient (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X))) :=
    fun x => Quotient.mk _ (Quotient.mk _ x)
  let H : Subgroup (Equiv.Perm X) :=
    { carrier := {σ | ∀ x, f (σ x) = f x}
      one_mem' := fun x => rfl
      mul_mem' := by
        intro σ τ hσ hτ x
        simp only [Set.mem_setOf_eq] at hσ hτ
        show f (σ (τ x)) = f x
        rw [hσ, hτ]
      inv_mem' := by
        intro σ hσ x
        simp only [Set.mem_setOf_eq] at hσ ⊢
        have := hσ (σ⁻¹ x)
        rw [show σ (σ⁻¹ x) = x from Equiv.apply_symm_apply σ x] at this
        exact this.symm }
  refine ⟨H, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨h, hh⟩, rfl⟩
    exact (hh x).symm
  · intro hxy
    refine ⟨⟨Equiv.swap x y, ?_⟩, ?_⟩
    · intro z
      show f (Equiv.swap x y z) = f z
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1
        exact hxy.symm
      · subst h2
        exact hxy
      · rfl
    · show Equiv.swap x y x = y
      exact Equiv.swap_apply_left x y
