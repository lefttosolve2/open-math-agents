import CollatzMaps

namespace LemmaPilot.Collatz

/-- The successive states through the return to 4. -/
theorem ternary_cycle_trace :
    (List.range 8).map (fun k => orbit ternaryStep k 4) =
      [4, 8, 11, 15, 5, 7, 12, 4] := by
  decide

/-- The distinguished point returns to 4 for the first time at step seven. -/
theorem ternary_least_period :
    orbit ternaryStep 7 4 = 4 ∧
      ∀ k : Nat, 0 < k → k < 7 → orbit ternaryStep k 4 ≠ 4 := by
  refine ⟨by decide, ?_⟩
  intro k hk hk7
  have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases h with h | h | h | h | h | h <;> subst k <;> decide

private theorem ternary_small_entry :
    ∀ n : Fin 16, 0 < n.val → ∃ k : Fin 16, orbit ternaryStep k.val n.val = 4 := by
  decide

/-- Section 6 of the paper reduces entry for every positive seed to first descent
for seeds above the largest point of the seven-cycle. -/
theorem ternary_entry_iff_first_descent :
    ternaryEntryConjecture ↔
      (∀ n : Nat, 15 < n → ∃ k : Nat, orbit ternaryStep k n < n) := by
  unfold ternaryEntryConjecture
  constructor
  · intro entry n hn
    obtain ⟨k, hk⟩ := entry n (by omega)
    exact ⟨k, by rw [hk]; omega⟩
  · intro descent n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hsmall : n ≤ 15
      · obtain ⟨k, hk⟩ := ternary_small_entry ⟨n, by omega⟩ hn
        exact ⟨k.val, hk⟩
      · obtain ⟨i, hi⟩ := descent n (by omega)
        obtain ⟨j, hj⟩ := ih (orbit ternaryStep i n) hi (orbit_pos ternaryStep_pos i n hn)
        exact ⟨i + j, (orbit_add ternaryStep i j n).trans hj⟩

end LemmaPilot.Collatz

#print axioms LemmaPilot.Collatz.classical_simulates_shortcut
#print axioms LemmaPilot.Collatz.ternary_cycle_trace
#print axioms LemmaPilot.Collatz.ternary_least_period
#print axioms LemmaPilot.Collatz.ternary_entry_iff_first_descent
