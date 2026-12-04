import OMAStatements.S_mo_158859

open OMA.S_mo_158859

theorem OMA.solution : type_of% @OMA.S_mo_158859.main := by
  intro Ω E m X h t ht
  have hmono : Monotone (natural X) := by
    intro a b hab
    unfold natural
    refine iSup_le fun s => iSup_le fun hs => ?_
    exact le_iSup_of_le s (le_iSup_of_le ⟨hs.1, hs.2.trans hab⟩ le_rfl)
  obtain ⟨δ, hδ, hconst⟩ := h t ht
  have hright : natural X (t + δ) ≤ natural X t := by
    unfold natural
    refine iSup_le fun s => iSup_le fun hs => ?_
    by_cases hst : s ≤ t
    · exact le_iSup_of_le s (le_iSup_of_le ⟨hs.1, hst⟩ le_rfl)
    · rw [show X s = X t from funext (hconst s (le_of_lt (lt_of_not_ge hst)) hs.2)]
      exact le_iSup_of_le t (le_iSup_of_le ⟨ht, le_rfl⟩ le_rfl)
  have hlt : t < t + δ := by linarith
  apply le_antisymm
  · exact le_iInf fun u => le_iInf fun hu => hmono hu.le
  · exact iInf_le_of_le (t + δ) (iInf_le_of_le hlt hright)
