import OMAStatements.S_arxiv_2103_09177

open Set OMA.S_arxiv_2103_09177

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := by
  intro F ι _ C R E p m k hb hm he hk
  dsimp only
  have hn (i) : (R '' C i).Nonempty := ⟨_, m i, hm i, rfl⟩
  constructor
  · intro hd
    apply le_csInf (range_nonempty_iff_nonempty.mpr ⟨k⟩)
    rintro _ ⟨i, rfl⟩
    have h : R (m k) - 2 * p i ≤ sInf (R '' C i) := by
      apply le_csInf (hn i)
      rintro _ ⟨f, hf, rfl⟩
      have h₁ := (abs_le.mp (hd k _ (hm k))).2
      have h₂ := (abs_le.mp (hd i _ hf)).1
      linarith [hk i, he i f hf]
    linarith
  · intro hC hp o ho hmin hd
    have hpi (i) : 0 ≤ p i := by
      have H := (hd i _ (ho i)).1
      linarith
    apply le_csInf (range_nonempty_iff_nonempty.mpr ⟨k⟩)
    rintro _ ⟨i, rfl⟩
    have hi : R (o i) ≤ sInf (R '' C i) := by
      apply le_csInf (hn i)
      rintro _ ⟨f, hf, rfl⟩
      exact hmin i f hf
    rcases le_total k i with h | h
    · have h₁ := (hd i _ (hC h (hm k))).1
      linarith [hk i, he i (o i) (ho i), hpi k, hpi i]
    · have h₁ := (hd k _ (hm k)).1
      have h₂ := (hd k _ (hC h (ho i))).2
      linarith [he k (o k) (ho k), hk i, he i (o i) (ho i), hpi k, hpi i]
