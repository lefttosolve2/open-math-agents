import OMAStatements.S_mo_158859
import Mathlib

open OMA.S_mo_158859 in
theorem OMA.solution : type_of% @OMA.S_mo_158859.main := by
  intro Ω E _ X hX t ht
  apply le_antisymm
  · refine le_iInf₂ fun u hu => ?_
    refine iSup₂_le fun s hs => ?_
    exact le_iSup₂_of_le (f := fun (s : ℝ) (_ : 0 ≤ s ∧ s ≤ u) => MeasurableSpace.comap (X s) inferInstance)
      s ⟨hs.1, hs.2.trans hu.le⟩ le_rfl
  · obtain ⟨δ, hδ, hX'⟩ := hX t ht
    refine iInf₂_le_of_le (t + δ) (by linarith) ?_
    refine iSup₂_le fun s hs => ?_
    by_cases hst : s ≤ t
    · exact le_iSup₂_of_le (f := fun (s : ℝ) (_ : 0 ≤ s ∧ s ≤ t) => MeasurableSpace.comap (X s) inferInstance)
        s ⟨hs.1, hst⟩ le_rfl
    · have : X s = X t := funext fun ω => hX' s (by linarith) hs.2 ω
      rw [this]
      exact le_iSup₂_of_le (f := fun (s : ℝ) (_ : 0 ≤ s ∧ s ≤ t) => MeasurableSpace.comap (X s) inferInstance)
        t ⟨ht, le_rfl⟩ le_rfl
