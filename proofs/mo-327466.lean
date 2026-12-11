import OMAStatements.S_mo_327466

open OMA.S_mo_327466 in
theorem OMA.solution : type_of% @OMA.S_mo_327466.main := by
  refine ⟨fun G R a => ⟨?_, ?_⟩, fun G Op arity act a => ⟨?_, ?_⟩⟩
  · rintro ⟨t⟩ C hG hR
    induction t with
    | ax h => exact hG h
    | step r _ ih => exact hR _ _ _ r ih
  · intro h
    exact h {b | Nonempty (ProofTree G R b)} (fun b hb => ⟨.ax hb⟩)
      (fun n p b r hp => ⟨.step r (fun i => (hp i).some)⟩)
  · rintro ⟨e, rfl⟩
    induction e with
    | primitive x => exact ⟨.ax x.2⟩
    | apply o e ih => exact ⟨.step (OperationRule.intro o _) (fun i => (ih i).some)⟩
  · rintro ⟨t⟩
    induction t with
    | ax h => exact ⟨.primitive ⟨_, h⟩, rfl⟩
    | step r _ ih =>
      cases r with
      | intro o p =>
        choose e he using ih
        exact ⟨.apply o e, by simp [DefExpr.value, he]⟩
