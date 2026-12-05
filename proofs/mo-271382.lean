import OMAStatements.S_mo_271382

open OMA.S_mo_271382

theorem OMA.solution : type_of% @OMA.S_mo_271382.main := by
  intro m n h x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := reln (m + 2)) x.val
  have hx : Ideal.Quotient.mk (reln m) p = 0 := by
    have hker : trunc (Nat.le_add_right m 2) x.val = 0 := x.property
    rw [← hp] at hker
    exact hker
  let y : stuntedK ((Nat.le_add_right m 2).trans h) :=
    ⟨Ideal.Quotient.mk (reln n) p, hx⟩
  refine ⟨y, Subtype.ext ?_⟩
  exact hp
