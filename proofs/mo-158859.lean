import OMAStatements.S_mo_158859
import Mathlib.Tactic

/-!
# Proof for MO 158859 (Right-continuity of filtration)

Monotonicity of `natural X` gives `natural X t ≤ ⨅ u > t, natural X u`. Conversely, given
`δ > 0` such that `X s = X t` on `[t, t + δ]`, instantiating the infimum at `u = t + δ`
shows `natural X (t + δ) ≤ natural X t`, establishing equality.
-/

/-- Proves `OMA.S_mo_158859.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_158859.main := by
  intro Ω E _ X hconst t ht
  dsimp only [OMA.S_mo_158859.natural]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun u htu => iSup₂_le fun s hs => ?_
    exact le_iSup_of_le s (le_iSup_of_le ⟨hs.1, hs.2.trans htu.le⟩ le_rfl)
  · rcases hconst t ht with ⟨δ, hδ, hst⟩
    refine (iInf₂_le (t + δ) (by linarith)).trans ?_
    refine iSup₂_le fun s hs => ?_
    by_cases hle : s ≤ t
    · exact le_iSup_of_le s (le_iSup_of_le ⟨hs.1, hle⟩ le_rfl)
    · have hts : t ≤ s := le_of_not_ge hle
      have hX : X s = X t := funext fun ω => hst s hts hs.2 ω
      rw [hX]
      exact le_iSup_of_le t (le_iSup_of_le ⟨ht, le_rfl⟩ le_rfl)
