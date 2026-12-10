import OMAStatements.S_mo_378576

open OMA.S_mo_378576

theorem OMA.solution : type_of% @OMA.S_mo_378576.main := by
  constructor
  · let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | z.1.2 = z.2.2}
    have hS : IsClosed S := by
      apply isClosed_eq
      · fun_prop
      · fun_prop
    let e : ℝ × (ℝ × ℝ) ≃ₜ S :=
      { toFun := fun q => ⟨((q.1 + q.2.1, q.2.2), q.2), rfl⟩
        invFun := fun z => (z.1.1.1 - z.1.2.1, z.1.2)
        left_inv := by
          rintro ⟨t, x, y⟩
          simp
        right_inv := by
          rintro ⟨⟨⟨u, v⟩, ⟨x, y⟩⟩, h⟩
          change v = y at h
          subst y
          simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    change IsProperMap ((fun z : S => (z : (ℝ × ℝ) × (ℝ × ℝ))) ∘ e)
    exact hS.isClosedEmbedding_subtypeVal.isProperMap.comp e.isProperMap
  · refine ⟨fun p => (1 + p.1 ^ 2)⁻¹, ?_, ?_, ?_⟩
    · apply Continuous.inv₀
      · fun_prop
      · intro p
        positivity
    · intro p
      positivity
    · rintro ⟨f, _hsmooth, hinv, hOrbit, hbound⟩
      have hshift (a b : ℝ) : f (a, b) = f (0, b) := by
        have h := hinv a (0, b)
        simpa [OMA.S_mo_378576.translate] using h
      have hzero (b : ℝ) : f (0, b) = 0 := by
        by_contra hb
        have ha : 0 < |f (0, b)| := abs_pos.mpr hb
        set a : ℝ := |f (0, b)|
        have h := hbound (a⁻¹, b)
        rw [hshift] at h
        change a < (1 + a⁻¹ ^ 2)⁻¹ at h
        have hden : 0 < 1 + a⁻¹ ^ 2 := by positivity
        have hmul : a * (1 + a⁻¹ ^ 2) < 1 := by
          have h' := mul_lt_mul_of_pos_right h hden
          rw [inv_mul_cancel₀ hden.ne'] at h'
          exact h'
        have hsq : a ^ 2 + 1 < a := by
          have h' := mul_lt_mul_of_pos_left hmul ha
          calc
            a ^ 2 + 1 = a * (a * (1 + a⁻¹ ^ 2)) := by
              field_simp [ha.ne']
              <;> ring
            _ < a * 1 := h'
            _ = a := mul_one a
        nlinarith [sq_nonneg (a - 1)]
      have hf : f = 0 := by
        funext p
        rcases p with ⟨a, b⟩
        exact (hshift a b).trans (hzero b)
      have hbad := (hOrbit (0, 0) (by simp [hf]) (0, 1)).mp (by simp [hf])
      norm_num at hbad
