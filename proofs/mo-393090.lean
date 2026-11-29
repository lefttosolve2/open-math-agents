import OMAStatements.S_mo_393090
import Mathlib

open OMA.S_mo_393090

theorem OMA.solution : type_of% @OMA.S_mo_393090.main := by
  intro f a b x hf h0 hax hxb hx
  rcases hx with hx | hx
  · have hm : x ∈ Set.Icc (a + f 0) (a + f 1) := ⟨by rw [h0]; linarith, hx.le⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one (continuousOn_const.add hf) hm
    exact ⟨t, ht, Or.inl e.symm⟩
  · have hm : x ∈ Set.Icc (b + f 1) (b + f 0) := ⟨hx.le, by rw [h0]; linarith⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one (continuousOn_const.add hf) hm
    exact ⟨t, ht, Or.inr e.symm⟩
