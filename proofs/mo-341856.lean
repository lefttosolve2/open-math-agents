import OMAStatements.S_mo_341856

theorem OMA.solution : type_of% @OMA.S_mo_341856.main := by
  refine ⟨?_, ?_⟩
  · intro A _ a b x ha hb hx
    have ha' : IsStarNormal a := ⟨ha⟩
    have hb' : IsStarNormal b := ⟨hb⟩
    exact (SemiconjBy.star_right ha' hb' hx).eq
  · intro R _ _ hBaer S _
    obtain ⟨e, he, hAnn⟩ := hBaer S
    refine ⟨1 - e, he.one_sub, ?_, ?_⟩
    · intro p hp
      have hpe : p * e = 0 := (hAnn e).mpr ⟨1, (mul_one e).symm⟩ p hp
      calc
        p * (1 - e) = p * 1 - p * e := mul_sub p 1 e
        _ = p := by rw [mul_one, hpe, sub_zero]
    · intro r _ hpr
      have h1r : ∀ a ∈ S, a * (1 - r) = 0 := by
        intro a ha
        calc
          a * (1 - r) = a * 1 - a * r := mul_sub a 1 r
          _ = 0 := by rw [mul_one, hpr a ha, sub_self]
      obtain ⟨y, hy⟩ := (hAnn (1 - r)).mp h1r
      have he1r : e * (1 - r) = 1 - r := by
        calc
          e * (1 - r) = e * (e * y) := by rw [hy]
          _ = (e * e) * y := (mul_assoc e e y).symm
          _ = e * y := by rw [he.isIdempotentElem.eq]
          _ = 1 - r := hy.symm
      have hprod : (1 - e) * (1 - r) = 0 := by
        calc
          (1 - e) * (1 - r) = 1 * (1 - r) - e * (1 - r) := sub_mul 1 e (1 - r)
          _ = 0 := by rw [one_mul, he1r, sub_self]
      calc
        (1 - e) * r = (1 - e) * (1 - (1 - r)) := by rw [sub_sub_cancel]
        _ = (1 - e) * 1 - (1 - e) * (1 - r) := mul_sub (1 - e) 1 (1 - r)
        _ = 1 - e := by rw [mul_one, hprod, sub_zero]
