import OMAStatements.S_mo_455180

theorem OMA.solution : type_of% @OMA.S_mo_455180.main := by
  intro p hp
  constructor
  · rintro ⟨q, hsurj, hq⟩
    by_contra hp2
    have hprime : p.Prime := hp.out
    have hne0 : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hge : 2 ≤ p := hprime.two_le
      omega
    have hmul2_surj : Function.Surjective (fun t : ZMod p => 2 * t) := by
      intro y
      refine ⟨(2 : ZMod p)⁻¹ * y, ?_⟩
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul]
    have hf_surj : Function.Surjective (fun y : ZMod p => 2 * y ^ 2 - 1) := by
      intro z
      obtain ⟨s, hs⟩ := hsurj z
      obtain ⟨t, rfl⟩ := hmul2_surj s
      refine ⟨q t, ?_⟩
      dsimp only at hs ⊢
      rw [hq t, hs]
    have hf_inj : Function.Injective (fun y : ZMod p => 2 * y ^ 2 - 1) :=
      Finite.injective_iff_surjective.mpr hf_surj
    have h1 : (1 : ZMod p) = -1 := hf_inj (by ring)
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = -1 + 1 := by rw [← h1]
          _ = 0 := by ring
      simpa [one_add_one_eq_two] using this
    exact hne0 h2
  · rintro rfl
    refine ⟨fun t => 1 - t, ?_, ?_⟩
    · intro y
      exact ⟨1 - y, by ring⟩
    · intro t
      fin_cases t <;> rfl
