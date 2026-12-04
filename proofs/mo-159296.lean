import OMAStatements.S_mo_159296

theorem OMA.solution : type_of% @OMA.S_mo_159296.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 0, by norm_num, squarefree_one⟩
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsf : Squarefree n
      · exact ⟨n, 1, by ring, hsf⟩
      · rw [Squarefree] at hsf
        push Not at hsf
        rcases hsf with ⟨k, hkk, hnu⟩
        have hk_gt : 1 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simp only [mul_zero, zero_dvd_iff] at hkk
            omega
          · have hk_ne1 : k ≠ 1 := by
              intro h1
              subst h1
              exact hnu isUnit_one
            omega
        rcases hkk with ⟨m, hm⟩
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hmp
          · simp at hm
            omega
          · exact hmp
        have hm_lt : m < n := by
          have hkk_gt : 1 < k * k := by nlinarith
          nlinarith
        rcases ih m hm_lt hm_pos with ⟨a, b, hab, hasf⟩
        refine ⟨a, k * b, ?_, hasf⟩
        calc
          (k * b) ^ 2 * a = k * k * (b ^ 2 * a) := by ring
          _ = k * k * m := by rw [hab]
          _ = n := hm.symm
