import OMAStatements.S_mo_328425

-- Proof against a statement another account has sent (pull request 158556); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328425.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hs
  constructor
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
    simp only [QuotientGroup.map_mk] at hab
    rw [QuotientGroup.eq] at hab ⊢
    rw [h, Subgroup.mem_comap, map_mul, map_inv]
    exact hab
  · intro y
    obtain ⟨g, hg⟩ := hs y
    exact ⟨QuotientGroup.mk g, by simpa using hg⟩
