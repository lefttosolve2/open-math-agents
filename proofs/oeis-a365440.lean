import OMAStatements.S_oeis_a365440

open OMA.S_oeis_a365440

private theorem runsThree : halfRuns 3 = [2,1] := by
  unfold halfRuns
  have h : Nat.sqrt 25 = 5 := Nat.sqrt_eq 5
  rw [show 8*3+1 = 25 by decide, h]
  decide

private theorem runsTwo : halfRuns 2 = [2] := by
  unfold halfRuns
  have h : Nat.sqrt 17 = 4 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))
    · exact Nat.le_sqrt.mpr (by decide)
  rw [show 8*2+1 = 17 by decide, h]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365440.main) := by
  intro h
  have witness : inColumn 3 1 := by
    let s : Finset Cell := {(0,2), (1,2)}
    let t : Finset Cell := {(2,0), (2,1)}
    refine ⟨s, t, ?_, ?_, ?_⟩
    · unfold twoParts connected separated widthOne
      have pair : s ∪ t = layer 3 := by
        unfold layer area
        rw [show 3-1 = 2 by decide, runsThree, runsTwo]
        decide +revert
      refine ⟨pair, ?_⟩
      clear pair
      decide +revert
    · decide +revert
    · decide +revert
  have bad := ((h.1 1 3 (by decide) (by decide)).mp witness) 0
  unfold difference at bad
  rw [show 3-1 = 2 by decide, runsThree, runsTwo] at bad
  change (0 : ℤ) = 1 at bad
  omega
