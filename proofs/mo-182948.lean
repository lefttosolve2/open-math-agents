import OMAStatements.S_mo_182948

open OMA.S_mo_182948

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n
  induction n with
  | zero =>
      intro f ht hf
      obtain ⟨i, hi, hit⟩ := ht
      obtain ⟨j, hj, hjf⟩ := hf
      have hiz : i = 0 := by omega
      have hjz : j = 0 := by omega
      subst i
      subst j
      simp [hit] at hjf
  | succ n ih =>
      intro f ht hf
      by_cases h : f n = f (n + 1)
      · have ht' : ∃ i ≤ n, f i = true := by
          obtain ⟨i, hi, hit⟩ := ht
          by_cases hin : i ≤ n
          · exact ⟨i, hin, hit⟩
          · have hieq : i = n + 1 := by omega
            subst i
            exact ⟨n, le_rfl, h.trans hit⟩
        have hf' : ∃ j ≤ n, f j = false := by
          obtain ⟨j, hj, hjf⟩ := hf
          by_cases hjn : j ≤ n
          · exact ⟨j, hjn, hjf⟩
          · have hjeq : j = n + 1 := by omega
            subst j
            exact ⟨n, le_rfl, h.trans hjf⟩
        obtain ⟨k, hk, hkf⟩ := ih f ht' hf'
        exact ⟨k, by omega, hkf⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
