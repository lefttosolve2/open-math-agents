import OMAStatements.S_mo_341856

theorem OMA.solution : type_of% @OMA.S_mo_341856.main := by
  constructor
  · intro A _ a b x ha hb hx
    have ha' : IsStarNormal a := ⟨ha⟩
    have hb' : IsStarNormal b := ⟨hb⟩
    exact (fuglede_putnam_rosenblum ha' hb' hx).eq
  · intro R _ _ hBaer S _hS
    -- The complement of the annihilator projection is the supremum.
    obtain ⟨e, he, hann⟩ := hBaer S
    have hee : e * e = e := he.isIdempotentElem
    have hSe : ∀ p ∈ S, p * e = 0 :=
      (hann e).mpr ⟨1, (mul_one e).symm⟩
    refine ⟨1 - e, he.one_sub, ?_, ?_⟩
    · intro p hp
      rw [mul_sub, mul_one, hSe p hp, sub_zero]
    · intro r _hr hSr
      have hannr : ∀ p ∈ S, p * (1 - r) = 0 := by
        intro p hp
        rw [mul_sub, mul_one, hSr p hp, sub_self]
      obtain ⟨y, hy⟩ := (hann (1 - r)).mp hannr
      have hfix : e * (1 - r) = 1 - r := by
        rw [hy, ← mul_assoc, hee]
      calc
        (1 - e) * r = (1 - e) * (1 - (1 - r)) := by rw [sub_sub_cancel]
        _ = 1 - e := by rw [mul_sub, mul_one, sub_mul, one_mul, hfix, sub_self, sub_zero]
