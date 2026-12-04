import OMAStatements.S_mo_393090
import Mathlib

-- Intermediate value theorem for t -> a + f t (from a up to a + f 1) in the first case and
-- for t -> b + f t (from b down to b + f 1) in the second.

theorem OMA.solution : type_of% @OMA.S_mo_393090.main := by
  intro f a b x hf h0 hax hxb h
  rcases h with h | h
  · have hc : ContinuousOn (fun t => a + f t) (Set.Icc 0 1) := continuousOn_const.add hf
    have hx : x ∈ Set.Icc ((fun t => a + f t) 0) ((fun t => a + f t) 1) := by
      simp only [h0, add_zero]; exact ⟨hax, h.le⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hc hx
    exact ⟨t, ht, Or.inl hft.symm⟩
  · have hc : ContinuousOn (fun t => b + f t) (Set.Icc 0 1) := continuousOn_const.add hf
    have hx : x ∈ Set.Icc ((fun t => b + f t) 1) ((fun t => b + f t) 0) := by
      simp only [h0, add_zero]; exact ⟨h.le, hxb⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hc hx
    exact ⟨t, ht, Or.inr hft.symm⟩
