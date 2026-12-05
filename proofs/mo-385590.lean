import OMAStatements.S_mo_385590
import Mathlib

/-!
Both sides are compared term by term. A term of the left side with `ψ (Φ f) = ⊤` is `⊥`;
otherwise it is bounded by the term of the right side at `g = Φ f`. Conversely, since
`ψ g` is finite, `(⨆ f, u f) - ψ g ≤ L` reduces to `u f - ψ (Φ f) ≤ L` for each fiber point.
-/

theorem OMA.solution : type_of% @OMA.S_mo_385590.main := by
  intro X Y _ _ _ _ Φ ψ hψ u
  apply le_antisymm
  · refine iSup_le fun f => ?_
    by_cases h : ψ (Φ f) = ⊤
    · rw [h, EReal.sub_top]
      exact bot_le
    · exact le_iSup_of_le (⟨Φ f, ⟨f, rfl⟩, h⟩ : {g : Y // g ∈ Set.range Φ ∧ ψ g ≠ ⊤})
        (EReal.sub_le_sub (le_iSup (fun f' : {f' : X // Φ f' = Φ f} => ((u f'.val : ℝ) : EReal))
          ⟨f, rfl⟩) le_rfl)
  · refine iSup_le fun g => ?_
    have hb : ψ g.val ≠ ⊥ := hψ _
    have ht : ψ g.val ≠ ⊤ := g.2.2
    rw [EReal.sub_le_iff_le_add (.inl hb) (.inl ht)]
    refine iSup_le fun f => ?_
    rw [← EReal.sub_le_iff_le_add (.inl hb) (.inl ht)]
    have hf := le_iSup (fun f : X => ((u f : ℝ) : EReal) - ψ (Φ f)) f.val
    rwa [f.2] at hf
