import OMAStatements.S_mo_510869

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨-1600 / 243, 484 / 243, -1587 / 243, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨20240 / 2187, by norm_num⟩
  · rintro ⟨q, hq⟩
    nlinarith [mul_self_nonneg q]
  · rintro ⟨q, hq⟩
    have h := congrArg Rat.den hq
    have hden : ((484 : ℚ) / 243).den = 243 := by
      have hcast := Rat.den_div_eq_of_coprime (a := 484) (b := 243) (by decide) (by decide)
      have h' : (((484 : ℚ) / 243).den : ℤ) = 243 := by
        simpa only [Int.cast_ofNat] using hcast
      omega
    rw [hden, ← pow_two, Rat.den_pow] at h
    by_cases hq : q.den ≤ 15
    · have h' := Nat.pow_le_pow_left hq 2
      norm_num at h'
      omega
    · have h' := Nat.pow_le_pow_left (show 16 ≤ q.den by omega) 2
      norm_num at h'
      omega
  · rintro ⟨q, hq⟩
    nlinarith [mul_self_nonneg q]
