import OMAReductions.R_oeis_a230261_R1

/-! Finite verification for oeis-a230261.R1 (range 4..73). -/

set_option maxHeartbeats 2000000 in
private lemma sola230261_c0 : ∀ n : ℕ, 4 ≤ n → n ≤ 73 →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧
      p + q = 2 * n - 1
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨11, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨13, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨13, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨17, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨17, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨17, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨23, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨23, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨23, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨11, 20, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨31, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨31, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨31, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨37, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨37, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨41, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨41, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨41, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨47, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨47, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨47, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨53, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨53, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨53, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨41, 20, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨61, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨61, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨61, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨67, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨67, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨67, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨73, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨73, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨73, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨61, 20, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨67, 16, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨83, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨83, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨83, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨67, 24, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨73, 20, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨67, 28, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨73, 24, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨97, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨97, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨101, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨103, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨103, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨107, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨107, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨107, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨67, 48, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨101, 16, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨103, 16, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨101, 20, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨107, 16, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨101, 24, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨107, 20, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨101, 28, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨107, 24, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨131, 2, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨131, 4, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨131, 6, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨83, 56, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨107, 34, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨97, 46, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨97, 48, by decide, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a230261_R1.H1 := by
  intro n hgt hle
  exact sola230261_c0 n (by omega) hle
