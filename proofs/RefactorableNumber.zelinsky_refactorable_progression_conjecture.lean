import FormalConjectures.Wikipedia.RefactorableNumber

theorem OMA.solution : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture := by
  rintro m n hm ⟨h0, hd⟩
  obtain ⟨p, hp, hg, hq⟩ := Nat.exists_prime_gt_modEq_one n (by omega : m ≠ 0)
  have h1 : p - 1 ≠ 0 := by omega
  refine ⟨_, lt_mul_of_one_lt_right h0 (Nat.one_lt_pow h1 hp.one_lt), ⟨mul_pos h0 (pow_pos hp.pos _), ?_⟩, ?_⟩
  · rw [((hp.coprime_iff_not_dvd.2 fun h => hg.not_ge (Nat.le_of_dvd h0 h)).symm.pow_right _).card_divisors_mul,
      Nat.divisors_prime_pow hp]
    simpa [Nat.sub_add_cancel hp.pos] using mul_dvd_mul hd (dvd_pow_self p h1)
  · simpa using (hq.pow (p - 1)).mul_left n
