import OMAStatements.S_mo_409078

open OMA.S_mo_409078

theorem OMA.solution : type_of% @OMA.S_mo_409078.main := by
  classical
  intro m n k counts
  let G := Perms m n
  let X := Colorings m n k counts
  letI : Finite X := inferInstanceAs (Finite {A : Fin m × Fin n → Fin k // _})
  letI : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun _ ↦ Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  have hcard (g : G) :
      Fintype.card (MulAction.fixedBy X g) =
        Nat.card {A : X // ∀ x, A.val (permute g x) = A.val x} := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight (fun A ↦ ?_)
    change act g A = A ↔ _
    constructor
    · intro h x
      have hx := congrArg (fun B : X ↦ B.val (permute g x)) h
      simpa [act] using hx.symm
    · intro h
      apply Subtype.ext
      funext x
      simpa [act] using (h ((permute g).symm x)).symm
  have hG : Fintype.card G = m.factorial * n.factorial := by
    simp [G, Perms, Fintype.card_perm]
  simpa only [hcard, ← Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient G X), hG]
    using (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X)).symm
