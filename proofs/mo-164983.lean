import OMAStatements.S_mo_164983

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  refine ⟨?_, fun ⟨h1, h2⟩ => IsKleinFour.not_isCyclic h1⟩
  letI : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (by rw [h]; norm_num)
  have hpow : ∀ g : G, g ^ 4 = 1 := fun g => by rw [← h]; exact pow_card_eq_one'
  have hdvd : Monoid.exponent G ∣ 4 := Monoid.exponent_dvd_of_forall_pow_eq_one hpow
  have : Monoid.exponent G = 1 ∨ Monoid.exponent G = 2 ∨ Monoid.exponent G = 4 := by
    have := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases (Monoid.exponent G) <;> simp_all
  rcases this with h1 | h2 | h4
  · exfalso
    have : Subsingleton G := Monoid.exp_eq_one_iff.mp h1
    have := Finite.card_le_one_iff_subsingleton.mpr this
    omega
  · right; exact ⟨h, h2⟩
  · left
    exact IsCyclic.of_exponent_eq_card (h4.trans h.symm)
