import OMAStatements.S_mo_72634

/-!
Answer to MathOverflow 72634, question 2): false. For `N = 2324` we have `⌈log₂ N⌉ = 12`, and none of the
thirteen numbers `2312, …, 2324` is a power of two or a power of two times an odd prime (the asker's own
computer run reports this gap). Each case is checked by bounding the exponent and `norm_num` on the
odd part.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72634.main) := by
  intro h
  obtain ⟨M, hM, a, hM'⟩ := h 2324 (by norm_num)
  have hc : Nat.clog 2 2324 = 12 := by decide +kernel
  rw [hc, Finset.mem_Icc] at hM
  obtain ⟨h1, h2⟩ := hM
  have ha : a ≤ 12 := by
    by_contra hcon
    have h13 : 2 ^ 13 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases hM' with e | ⟨p, hp, -, e⟩
    · omega
    · have := hp.one_lt
      have : 2 ^ a ≤ 2 ^ a * p := Nat.le_mul_of_pos_right _ (by omega)
      omega
  interval_cases M
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2312 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 1156 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 578 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 289 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2313 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2314 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 1157 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2315 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2316 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 1158 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 579 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2317 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2318 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 1159 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2319 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2320 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 1160 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 580 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 290 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 145 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2321 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2322 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 1161 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2323 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
  · rcases hM' with e | ⟨p, hp, hp2, e⟩
    · interval_cases a <;> norm_num at e
    · interval_cases a
      · have hpv : p = 2324 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 1162 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · have hpv : p = 581 := by norm_num at e <;> omega
        subst hpv; norm_num at hp
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
      · norm_num at e <;> omega
