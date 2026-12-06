import OMAStatements.S_mo_31315

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  refine ⟨?_, ?_⟩
  · intro S hS
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      let X : Set ℝ := Prod.fst '' S
      let Y : Set ℝ := Prod.snd '' S
      have hXne : X.Nonempty := ⟨x₀.1, x₀, hx₀, rfl⟩
      have hYne : Y.Nonempty := ⟨x₀.2, x₀, hx₀, rfl⟩
      have hXbdd : BddBelow X := ⟨x₀.1 - 1, fun u hu => by
        obtain ⟨y, hy, rfl⟩ := hu
        have := hS x₀ hx₀ y hy
        dsimp [OMA.S_mo_31315.sqDist] at this
        nlinarith⟩
      have hYbdd : BddBelow Y := ⟨x₀.2 - 1, fun v hv => by
        obtain ⟨y, hy, rfl⟩ := hv
        have := hS x₀ hx₀ y hy
        dsimp [OMA.S_mo_31315.sqDist] at this
        nlinarith⟩
      refine ⟨sInf X, sInf Y, fun y hy => ?_⟩
      refine ⟨csInf_le hXbdd ⟨y, hy, rfl⟩, ?_, csInf_le hYbdd ⟨y, hy, rfl⟩, ?_⟩
      · have hle : y.1 - 1 ≤ sInf X := le_csInf hXne fun u hu => by
          obtain ⟨z, hz, rfl⟩ := hu
          have := hS y hy z hz
          dsimp [OMA.S_mo_31315.sqDist] at this
          nlinarith
        linarith
      · have hle : y.2 - 1 ≤ sInf Y := le_csInf hYne fun v hv => by
          obtain ⟨z, hz, rfl⟩ := hv
          have := hS y hy z hz
          dsimp [OMA.S_mo_31315.sqDist] at this
          nlinarith
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact ⟨0, 0, Set.empty_subset _⟩
  · intro a b x hx y hy
    dsimp [OMA.S_mo_31315.box] at hx hy
    dsimp [OMA.S_mo_31315.sqDist]
    nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
