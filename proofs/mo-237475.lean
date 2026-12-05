import OMAStatements.S_mo_237475

-- Problem: mo-237475
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  have hv : ∀ (x0 x1 x2 x3 x4 x5 : ℚ) (i : Fin 6), (![x0, x1, x2, x3, x4, x5] : Fin 6 → ℚ) i = if i = 0 then x0 else if i = 1 then x1 else if i = 2 then x2 else if i = 3 then x3 else if i = 4 then x4 else x5 := by
    intro x0 x1 x2 x3 x4 x5 i
    fin_cases i <;> rfl
  have hb : ∀ (a b : OMA.S_mo_237475.D) (i : Fin 6), OMA.S_mo_237475.bracket a b i = if i = 0 then 0 else if i = 1 then 0 else if i = 2 then a 0 * b 1 - b 0 * a 1 else if i = 3 then a 1 * b 5 - b 1 * a 5 else if i = 4 then b 0 * a 5 - a 0 * b 5 else 0 := by
    intro a b i
    exact hv _ _ _ _ _ _ i
  have b0 : ∀ a b : OMA.S_mo_237475.D, OMA.S_mo_237475.bracket a b 0 = 0 := fun a b => rfl
  have b1 : ∀ a b : OMA.S_mo_237475.D, OMA.S_mo_237475.bracket a b 1 = 0 := fun a b => rfl
  have b2 : ∀ a b : OMA.S_mo_237475.D, OMA.S_mo_237475.bracket a b 2 = a 0 * b 1 - b 0 * a 1 := fun a b => rfl
  have b3 : ∀ a b : OMA.S_mo_237475.D, OMA.S_mo_237475.bracket a b 3 = a 1 * b 5 - b 1 * a 5 := fun a b => rfl
  have b4 : ∀ a b : OMA.S_mo_237475.D, OMA.S_mo_237475.bracket a b 4 = b 0 * a 5 - a 0 * b 5 := fun a b => rfl
  have b5 : ∀ a b : OMA.S_mo_237475.D, OMA.S_mo_237475.bracket a b 5 = 0 := fun a b => rfl
  have hp : ∀ a b : OMA.S_mo_237475.D, OMA.S_mo_237475.pairing a b = a 0 * b 3 + a 1 * b 4 + a 2 * b 5 + b 0 * a 3 + b 1 * a 4 + b 2 * a 5 := fun a b => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    funext i
    fin_cases i <;> simp only [Pi.add_apply, b0, b1, b2, b3, b4, b5, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  · intro q a b
    funext i
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, b0, b1, b2, b3, b4, b5, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  · intro a b
    funext i
    fin_cases i <;> simp only [Pi.neg_apply, b0, b1, b2, b3, b4, b5, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  · intro a b c
    funext i
    fin_cases i <;> simp only [Pi.zero_apply, b0, b1, b2, b3, b4, b5, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  · refine ⟨![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], fun h => ?_⟩
    have h2 := congrFun h 2
    rw [b2] at h2
    norm_num at h2
  · intro a b c
    simp only [hp, Pi.add_apply]
    ring
  · intro q a b
    simp only [hp, Pi.smul_apply, smul_eq_mul]
    ring
  · intro a b
    simp only [hp]
    ring
  · intro a b c
    simp only [hp, b0, b1, b2, b3, b4, b5]
    ring
  · rintro a b ⟨ha3, ha4, ha5⟩ ⟨hb3, hb4, hb5⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [b3, ha5, hb5]
      ring
    · rw [b4, ha5, hb5]
      ring
    · exact b5 a b
  · rintro a b ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩
    refine ⟨b0 a b, b1 a b, ?_⟩
    rw [b2, ha0, ha1, hb0, hb1]
    ring
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    funext i
    fin_cases i <;> simp
  · rintro a ⟨⟨h3, h4, h5⟩, ⟨h0, h1, h2⟩⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have h1 := h ![1, 0, 0, 0, 0, 0] ⟨rfl, rfl, rfl⟩
        rw [hp] at h1
        simpa using h1
      · have h1 := h ![0, 1, 0, 0, 0, 0] ⟨rfl, rfl, rfl⟩
        rw [hp] at h1
        simpa using h1
      · have h1 := h ![0, 0, 1, 0, 0, 0] ⟨rfl, rfl, rfl⟩
        rw [hp] at h1
        simpa using h1
    · rintro ⟨h3, h4, h5⟩ b ⟨hb3, hb4, hb5⟩
      rw [hp, h3, h4, h5, hb3, hb4, hb5]
      ring
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have h1 := h ![0, 0, 0, 1, 0, 0] ⟨rfl, rfl, rfl⟩
        rw [hp] at h1
        simpa using h1
      · have h1 := h ![0, 0, 0, 0, 1, 0] ⟨rfl, rfl, rfl⟩
        rw [hp] at h1
        simpa using h1
      · have h1 := h ![0, 0, 0, 0, 0, 1] ⟨rfl, rfl, rfl⟩
        rw [hp] at h1
        simpa using h1
    · rintro ⟨h0, h1, h2⟩ b ⟨hb0, hb1, hb2⟩
      rw [hp, h0, h1, h2, hb0, hb1, hb2]
      ring
