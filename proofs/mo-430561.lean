import OMAStatements.S_mo_430561

theorem OMA.solution : type_of% @OMA.S_mo_430561.main := by
  intro p n hp hn
  rintro ⟨f, hf⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpn0 : p ^ n ≠ 0 := pow_ne_zero n hp0
  haveI : NeZero p := ⟨hp0⟩
  haveI : NeZero (p ^ n) := ⟨hpn0⟩
  have h1 : Fintype.card (ZMod (p ^ n)) ≤ Fintype.card (ZMod p) :=
    Fintype.card_le_of_injective f hf
  rw [ZMod.card, ZMod.card] at h1
  have hp2 : 2 ≤ p := hp.two_le
  have hn2 : 2 ≤ n := hn
  have h2 : p ^ 2 ≤ p ^ n := pow_le_pow_right₀ (by omega) hn2
  have h3 : p < p ^ 2 := by nlinarith
  omega
