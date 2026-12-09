import OMAStatements.S_oeis_a131397

open OMA.S_oeis_a131397

theorem OMA.solution : type_of% @OMA.S_oeis_a131397.main := by
  intro d hz hb
  ext n
  change d n < 0 ↔ 0 < n ∧ ¬ 0 < d n
  constructor
  · intro hn
    constructor
    · apply Nat.pos_of_ne_zero
      intro e
      subst n
      omega
    · omega
  · rintro ⟨hn, hp⟩
    have hne : d n ≠ 0 := by
      intro h
      have e : n = 0 := hb.injective (h.trans hz.symm)
      omega
    omega
