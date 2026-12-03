import OMAStatements.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hcont hfa
  constructor
  · intro hne t ht
    by_contra hle
    push Not at hle
    have hcont' : ContinuousOn f (Set.Icc a t) := hcont.mono (Set.Icc_subset_Icc_right ht.2)
    have h0mem : (0 : ℝ) ∈ Set.Icc (f t) (f a) := ⟨hle, le_of_lt hfa⟩
    have himg : Set.Icc (f t) (f a) ⊆ f '' Set.Icc a t :=
      intermediate_value_Icc' ht.1 hcont'
    rcases himg h0mem with ⟨c, hc, hfc⟩
    exact hne c ⟨hc.1, le_trans hc.2 ht.2⟩ hfc
  · intro hpos t ht
    exact ne_of_gt (hpos t ht)
