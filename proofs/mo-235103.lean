import OMAStatements.S_mo_235103

namespace OMA.P_mo_235103
open OMA.S_mo_235103

theorem solution : ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b →
    ContinuousOn f (Set.Icc a b) → 0 < f a →
    ((∀ t ∈ Set.Icc a b, f t ≠ 0) ↔ ∀ t ∈ Set.Icc a b, 0 < f t) := by
  intro f a b hab hf hfa
  constructor
  · intro hne t ht
    by_contra hle
    have hft : f t ≤ 0 := not_lt.mp hle
    have hcont : ContinuousOn f (Set.Icc a t) := hf.mono (Set.Icc_subset_Icc_right ht.2)
    have h0 : (0 : ℝ) ∈ Set.Icc (f t) (f a) := ⟨hft, le_of_lt hfa⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 hcont h0
    exact hne c ⟨hc.1, le_trans hc.2 ht.2⟩ hfc
  · intro hpos t ht
    exact ne_of_gt (hpos t ht)

end OMA.P_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := OMA.P_mo_235103.solution
