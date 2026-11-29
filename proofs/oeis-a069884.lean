import OMAStatements.S_oeis_a069884

open OMA.S_oeis_a069884

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069884.main) := by
  rintro ⟨a, ha, C, hC⟩
  let n := C + 2
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hpal : isPalPow (a n) n := (ha n hn).1.1
  obtain ⟨hm, _, k, hk⟩ := hpal
  have hk₂ : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · rw [hk, zero_pow (by omega)] at hm
      omega
    · simp [hk] at hm
  have hpow : 2 ^ n ≤ a n := hk ▸ Nat.pow_le_pow_left hk₂ n
  have hCn : C < n := by dsimp [n]; omega
  have hlt : C < 2 ^ n :=
    lt_trans hCn Nat.lt_two_pow_self
  exact (not_lt_of_ge (hC n hn)) (lt_of_lt_of_le hlt hpow)
