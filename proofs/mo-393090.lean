import OMAStatements.S_mo_393090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_393090.main := by
  intro f a b x hf hzero hax hxb hout
  let g : ℝ → ℝ := fun t => f t
  rcases hout with hleft | hright
  · have hx : x - a ∈ Set.Icc (f 0) (f 1) := by
      constructor
      · linarith
      · linarith
    have him : x - a ∈ f '' Set.Icc (0 : ℝ) 1 :=
      intermediate_value_Icc (by norm_num) hf hx
    rcases him with ⟨t, ht, hft⟩
    refine ⟨t, ht, Or.inl ?_⟩
    linarith
  · have hx : x - b ∈ Set.Icc (f 1) (f 0) := by
      constructor
      · linarith
      · linarith
    have him : x - b ∈ f '' Set.Icc (0 : ℝ) 1 :=
      intermediate_value_Icc' (by norm_num) hf hx
    rcases him with ⟨t, ht, hft⟩
    refine ⟨t, ht, Or.inr ?_⟩
    linarith