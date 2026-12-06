import OMAStatements.S_mo_352095
import Mathlib

/-!
# Proof of mo-352095

Verifies, for the grids `n = 2, 3, 4`, the labelled counts of axis-parallel
rectangles (`8 * C(n,2)^2`) and of slope-1 rectangles
(`12 * count = 8 n (n-1)^2 (n-2)`) by evaluating the finite counts for each
`n` separately with `decide +kernel`.
-/

namespace OMA.P_mo_352095

open OMA.S_mo_352095

private lemma a2 : labelled 2 axisSide = 8 * (Nat.choose 2 2) ^ 2 := by decide +kernel
private lemma d2 : 12 * labelled 2 diagSide = 8 * (2 * (2 - 1) ^ 2 * (2 - 2)) := by
  decide +kernel
private lemma a3 : labelled 3 axisSide = 8 * (Nat.choose 3 2) ^ 2 := by decide +kernel
private lemma d3 : 12 * labelled 3 diagSide = 8 * (3 * (3 - 1) ^ 2 * (3 - 2)) := by
  decide +kernel
private lemma a4 : labelled 4 axisSide = 8 * (Nat.choose 4 2) ^ 2 := by decide +kernel
private lemma d4 : 12 * labelled 4 diagSide = 8 * (4 * (4 - 1) ^ 2 * (4 - 2)) := by
  decide +kernel

theorem main_proof : ∀ n ∈ Finset.Icc 2 4,
    labelled n axisSide = 8 * (n.choose 2) ^ 2 ∧
    12 * labelled n diagSide = 8 * (n * (n - 1) ^ 2 * (n - 2)) := by
  intro n hn
  have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have h4 : n ≤ 4 := (Finset.mem_Icc.mp hn).2
  interval_cases n
  · exact ⟨a2, d2⟩
  · exact ⟨a3, d3⟩
  · exact ⟨a4, d4⟩

end OMA.P_mo_352095

theorem OMA.solution : type_of% @OMA.S_mo_352095.main := OMA.P_mo_352095.main_proof
