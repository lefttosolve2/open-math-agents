import OMAStatements.S_mo_327466

open OMA.S_mo_327466

theorem OMA.solution : type_of% @OMA.S_mo_327466.main := by
  constructor
  · intro A G R a
    constructor
    · rintro ⟨t⟩ C hG hR
      induction t with
      | ax h => exact hG h
      | step r _ ih => exact hR _ _ _ r ih
    · intro h
      apply h {x | Nonempty (ProofTree G R x)}
      · intro x hx
        exact ⟨ProofTree.ax hx⟩
      · intro n p b r hp
        exact ⟨ProofTree.step r (fun i => (hp i).some)⟩
  · intro A G Op arity act a
    constructor
    · rintro ⟨e, rfl⟩
      induction e with
      | primitive x => exact ⟨ProofTree.ax x.2⟩
      | apply o e ih =>
        simp only [DefExpr.value]
        exact ⟨ProofTree.step (OperationRule.intro o _) (fun i => (ih i).some)⟩
    · rintro ⟨t⟩
      induction t with
      | ax h => exact ⟨DefExpr.primitive ⟨_, h⟩, rfl⟩
      | step r _ ih =>
        cases r with
        | intro o p =>
          choose e he using ih
          exact ⟨DefExpr.apply o e, by simp only [DefExpr.value, he]⟩
