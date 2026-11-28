import OMAStatements.S_mo_188619

theorem OMA.solution : type_of% @OMA.S_mo_188619.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩
    constructor
    · intro hxy
      dsimp only at hxy
      by_cases hx : x = -1
      · subst hx
        have hy : y = 0 := by nlinarith
        subst hy
        refine ⟨none, rfl, ?_⟩
        rintro (_ | s) hs
        · rfl
        · exfalso
          simp only [OMA.S_mo_188619.rationalStereographic, Prod.mk.injEq] at hs
          have hden : (0 : ℚ) < 1 + s ^ 2 := by positivity
          have h1 : 1 - s ^ 2 = -(1 + s ^ 2) := by
            rw [div_eq_iff hden.ne'] at hs
            linarith [hs.1]
          linarith
      · have hx1 : 1 + x ≠ 0 := by
          intro h
          apply hx
          linarith
        refine ⟨some (y / (1 + x)), ?_, ?_⟩
        · simp only [OMA.S_mo_188619.rationalStereographic, Prod.mk.injEq]
          have hden : 1 + (y / (1 + x)) ^ 2 ≠ 0 := by positivity
          constructor
          · field_simp
            linear_combination -(1 + x) * hxy
          · field_simp
            linear_combination -y * hxy
        · rintro (_ | s) hs
          · simp only [OMA.S_mo_188619.rationalStereographic, Prod.mk.injEq] at hs
            exact absurd hs.1.symm hx
          · simp only [OMA.S_mo_188619.rationalStereographic, Prod.mk.injEq] at hs
            have hden : (1 + s ^ 2 : ℚ) ≠ 0 := by positivity
            congr 1
            rcases hs with ⟨hx_eq, hy_eq⟩
            rw [div_eq_iff hden] at hx_eq hy_eq
            rw [eq_div_iff hx1]
            have h1 : (1 + s ^ 2) * (s * (1 + x)) = (1 + s ^ 2) * y := by
              linear_combination hy_eq - s * hx_eq
            exact mul_left_cancel₀ hden h1
    · rintro ⟨t, ht, -⟩
      rcases t with _ | s
      · simp only [OMA.S_mo_188619.rationalStereographic, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        norm_num
      · simp only [OMA.S_mo_188619.rationalStereographic, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        have hden : (1 + s ^ 2 : ℚ) ≠ 0 := by positivity
        field_simp
        ring
  · rintro (_ | s)
    · constructor
      · simp [OMA.S_mo_188619.gaussianRepresentative]
      · simp only [OMA.S_mo_188619.rationalStereographic, OMA.S_mo_188619.complexPoint,
          OMA.S_mo_188619.gaussianRepresentative, Rat.cast_neg, Rat.cast_one, Rat.cast_zero,
          zero_mul, add_zero, Complex.star_def, Complex.conj_I]
        rw [div_neg, div_self Complex.I_ne_zero]
    · have hne : OMA.S_mo_188619.gaussianRepresentative (some s) ≠ 0 := by
        intro h
        have hre := congr_arg Complex.re h
        simp [OMA.S_mo_188619.gaussianRepresentative] at hre
      refine ⟨hne, ?_⟩
      have hstar : star (OMA.S_mo_188619.gaussianRepresentative (some s)) ≠ 0 :=
        star_ne_zero.mpr hne
      rw [eq_div_iff hstar]
      simp only [OMA.S_mo_188619.rationalStereographic, OMA.S_mo_188619.complexPoint,
        OMA.S_mo_188619.gaussianRepresentative, Complex.star_def, map_add, map_one, map_mul,
        map_ratCast, Complex.conj_I, mul_neg]
      have hden_q : (1 + s ^ 2 : ℚ) ≠ 0 := by positivity
      have hden_c2 : (1 + (s : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_q
      push_cast
      field_simp [hden_c2]
      ring_nf
      rw [Complex.I_sq]
      ring
