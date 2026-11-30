import OMAStatements.S_mo_297733

open OMA.S_mo_297733

private def sieveValues : Finset ℕ := {1, 2, 3, 7, 43}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem powersetClosed :
    ∀ T ∈ sieveValues.powerset, (∏ x ∈ T, x + 1).Prime →
      (∏ x ∈ T, x + 1) ∈ sieveValues := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_297733.main := by
  intro n
  change Reach n ↔ n ∈ sieveValues
  constructor
  · intro h
    induction h with
    | base => decide
    | step T _ _ hp ih =>
      exact powersetClosed T (Finset.mem_powerset.mpr ih) hp
  · have h2 : Reach 2 := by
      simpa using Reach.step {1} (by decide) (by simpa using Reach.base) (by decide)
    have h3 : Reach 3 := by
      simpa using Reach.step {2} (by decide) (by simpa using h2) (by decide)
    have h7 : Reach 7 := by
      apply Reach.step {2, 3} (by decide) _ (by decide)
      simpa using And.intro h2 h3
    have h43 : Reach 43 := by
      apply Reach.step {2, 3, 7} (by decide) _ (by decide)
      simpa using And.intro h2 (And.intro h3 h7)
    simp only [sieveValues, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Reach.base
    · exact h2
    · exact h3
    · exact h7
    · exact h43
