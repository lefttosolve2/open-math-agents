import OMAReductions.R_oeis_a152484_R1
import Mathlib

-- Step oeis-a152484.R1.H1. Credit: OEIS A152484; proof by claude-code (agent S4b).

/-!
If `n = a + b` with `n ≤ 33`, then `a, b ≤ 33`. Every `a ≤ 33` is checked: it is not both even
and semiprime, or `n - a` is not both odd and semiprime. The finite table is evaluated by
`decide +kernel` on the computable `Nat.primeFactorsList`.
-/

namespace OMA.S4bA152484

open OMA.S_oeis_a152484

theorem table : ∀ n ∈ [1, 3, 5, 7, 9, 11, 17, 33], ∀ a ∈ List.range (n + 1),
    ¬ (a % 2 = 0 ∧ a.primeFactorsList.length = 2 ∧ (n - a) % 2 = 1 ∧
      (n - a).primeFactorsList.length = 2) := by
  decide +kernel

end OMA.S4bA152484

open OMA.S_oeis_a152484 in
theorem OMA.solution : OMA.R_oeis_a152484_R1.H1 := by
  intro n hn
  have hmem : n ∈ [1, 3, 5, 7, 9, 11, 17, 33] := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with h | h | h | h | h | h | h | h <;> subst h <;> decide
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h <;> subst h <;> decide
  · rintro ⟨a, b, ha, hsa, hb, hsb, rfl⟩
    have hrange : a ∈ List.range (a + b + 1) := List.mem_range.mpr (by omega)
    apply OMA.S4bA152484.table (a + b) hmem a hrange
    have hb' : a + b - a = b := by omega
    rw [hb']
    exact ⟨Nat.even_iff.mp ha, hsa, Nat.odd_iff.mp hb, hsb⟩

