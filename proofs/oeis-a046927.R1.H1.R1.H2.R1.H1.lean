import OMAReductions.R_oeis_a046927_R1_H1_R1_H2_R1

-- Step oeis-a046927.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a046927.R1.H1.R1.H2.R1
-- Credit: @gwr0-0
-- H1 := ∀ n, 5000 < n → n ≤ 5150 → Odd n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q
-- Certificate: one (p,q) witness per odd n in (5000,5150]; p ≤ 193, q ≤ 2557.

theorem OMA.solution : OMA.R_oeis_a046927_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2 hodd
  obtain ⟨k, hk⟩ := hodd
  interval_cases n
  · exact ⟨47, 2477, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨109, 2447, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨59, 2473, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨53, 2477, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨3, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨5, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨7, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨61, 2477, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨11, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨13, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨67, 2477, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨17, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨19, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨73, 2477, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨23, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨97, 2467, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨79, 2477, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨29, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨31, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨157, 2441, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨107, 2467, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨37, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨3, 2521, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨5, 2521, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨7, 2521, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨97, 2477, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨11, 2521, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨13, 2521, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨103, 2477, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨17, 2521, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨19, 2521, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨109, 2477, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨3, 2531, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨5, 2531, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨7, 2531, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨29, 2521, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨11, 2531, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨13, 2531, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨71, 2503, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨17, 2531, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨3, 2539, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨5, 2539, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨7, 2539, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨193, 2447, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨3, 2543, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨5, 2543, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨7, 2543, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨17, 2539, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨11, 2543, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨13, 2543, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨3, 2549, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨5, 2549, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨3, 2551, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨5, 2551, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨7, 2551, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨13, 2549, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨11, 2551, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨13, 2551, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨3, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨5, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨7, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨37, 2543, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨11, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨13, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨31, 2549, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨17, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨19, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨37, 2549, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨23, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨37, 2551, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨43, 2549, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨29, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨31, 2557, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨61, 2543, by norm_num, by norm_num, by omega⟩
  · omega
  · exact ⟨47, 2551, by norm_num, by norm_num, by omega⟩
  · omega

