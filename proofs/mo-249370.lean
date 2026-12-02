import OMAStatements.S_mo_249370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249370.main := by
  rintro ⟨F, -, hinf, hbot, hprime⟩
  set c := sInf F with hc
  have hcF : c ∈ F := hinf F le_rfl
  have hc0 : ⊥ < c := by
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ c) with h | h
    · exact absurd (h ▸ hcF) hbot
    · exact h
  have hsup : sSup (Set.Iio c) = c := by
    apply le_antisymm
    · exact sSup_le fun x hx => le_of_lt hx
    · refine le_of_forall_lt fun b hb => ?_
      obtain ⟨d, hbd, hdc⟩ := exists_between hb
      exact lt_of_lt_of_le hbd (le_sSup hdc)
  obtain ⟨s, hs, hsF⟩ := hprime _ (hsup ▸ hcF)
  exact absurd (sInf_le hsF) (not_le_of_gt hs)
