import OMAStatements.S_mo_394525

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := by
  classical
  intro X G K _ _ _ _
  let f := fun x : X => Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X))) (Quotient.mk (MulAction.orbitRel G X) x)
  let H : Subgroup (Equiv.Perm X) := {
    carrier := {p | ∀ x : X, f (p x) = f x}
    one_mem' := fun x => rfl
    mul_mem' := by
      intro a b ha hb x
      exact (ha (b x)).trans (hb x)
    inv_mem' := by
      intro a ha x
      change f (a.symm x) = f x
      simpa only [Equiv.apply_symm_apply] using (ha (a.symm x)).symm }
  refine ⟨H, fun x y => ?_⟩
  change (∃ h : H, (h : Equiv.Perm X) • x = y) ↔ f x = f y
  constructor
  · rintro ⟨h, hh⟩
    change (h : Equiv.Perm X) x = y at hh
    have hm : f ((h : Equiv.Perm X) x) = f x := h.property x
    exact (hh ▸ hm).symm
  · intro hxy
    refine ⟨⟨Equiv.swap x y, ?_⟩, ?_⟩
    · change ∀ z, f (Equiv.swap x y z) = f z
      intro z
      by_cases hx : z = x
      · subst z
        rw [Equiv.swap_apply_left]
        exact hxy.symm
      by_cases hy : z = y
      · subst z
        rw [Equiv.swap_apply_right]
        exact hxy
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
    · change Equiv.swap x y x = y
      exact Equiv.swap_apply_left x y
