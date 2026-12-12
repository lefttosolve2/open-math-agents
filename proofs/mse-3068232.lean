import OMAStatements.S_mse_3068232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3068232.main := by
  intro S R hS hRS hcof
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have hRe : R = ∅ := Set.subset_eq_empty hRS hSe
    rw [hSe, hRe]
  · obtain ⟨x0, hx0⟩ := hSne
    obtain ⟨r0, hr0, _⟩ := hcof x0 hx0
    have hRne : R.Nonempty := ⟨r0, hr0⟩
    have hR : BddAbove R := hS.mono hRS
    apply le_antisymm
    · apply csSup_le ⟨x0, hx0⟩
      intro x hx
      obtain ⟨r, hr, hxr⟩ := hcof x hx
      exact le_trans hxr (le_csSup hR hr)
    · exact csSup_le_csSup hS hRne hRS
