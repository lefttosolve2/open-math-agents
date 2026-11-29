import OMAStatements.S_mo_394525

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := by
  classical
  intro X G K _ _ _ _
  let q := fun x : X =>
    Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
      (Quotient.mk (MulAction.orbitRel G X) x)
  let H : Subgroup (Equiv.Perm X) :=
    { carrier := {e | ∀ x, q (e x) = q x}
      one_mem' := fun _ => rfl
      mul_mem' := by
        intro a b ha hb x
        exact (ha (b x)).trans (hb x)
      inv_mem' := by
        intro a ha x
        have h := ha (a.symm x)
        simpa using h.symm }
  refine ⟨H, fun x y => ?_⟩
  change (∃ h : H, (h : Equiv.Perm X) x = y) ↔ q x = q y
  constructor
  · rintro ⟨⟨h, hh⟩, rfl⟩
    exact (hh x).symm
  · intro h
    refine ⟨⟨Equiv.swap x y, ?_⟩, Equiv.swap_apply_left x y⟩
    intro z
    rw [Equiv.swap_apply_def]
    split_ifs with hx hy
    · simpa [hx] using h.symm
    · simpa [hy] using h
    · rfl
