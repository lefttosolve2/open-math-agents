import OMAStatements.S_mo_283336

theorem OMA.solution : type_of% @OMA.S_mo_283336.main := by
  intro A _ r s hrs hns
  have hdec : ∀ i, Fintype.card (A (i + 1)) < Fintype.card (A i) := by
    intro i
    have hinj : Function.Injective (s i) := by
      intro x y hxy
      have := congrArg (r i) hxy
      simpa [hrs i x, hrs i y] using this
    have hle : Fintype.card (A (i + 1)) ≤ Fintype.card (A i) :=
      Fintype.card_le_of_injective (s i) hinj
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hbij : Function.Bijective (s i) :=
      (Fintype.bijective_iff_injective_and_card (s i)).2 ⟨hinj, heq⟩
    exact hns i hbij.surjective
  have hbound : ∀ n, Fintype.card (A n) + n ≤ Fintype.card (A 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hdec n
      omega
  have hcontra := hbound (Fintype.card (A 0) + 1)
  omega
