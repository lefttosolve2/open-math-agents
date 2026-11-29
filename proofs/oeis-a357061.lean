import OMAStatements.S_oeis_a357061

open OMA.S_oeis_a357061

theorem OMA.solution : type_of% @OMA.S_oeis_a357061.main := by
  intro n ho hn
  by_cases h : n ≤ 41
  · obtain ⟨k,hk⟩ := ho
    have hkmin : 2 ≤ k := by omega
    have hkmax : k ≤ 20 := by omega
    interval_cases k <;> subst n <;> decide +kernel
  · have hzero : a n = 0 := by
      unfold a
      have hlen : ([4,12,36,76,132,180,292,348,516,604,804,892,1156,1284,1572,1708,2052,2180,2596,2796,3204,3412,3876,4012,4612,4860,5412,5668,6276,6508,7204,7460,8172,8524,9252,9516,10372,10740,11532,11900,12804,13100] : List ℕ).length ≤ n := by
        change 42 ≤ n
        omega
      simp only [List.getD, List.getElem?_eq_none hlen, Option.getD_none]
    rw [hzero]
    exact Nat.ne_of_lt (by positivity)