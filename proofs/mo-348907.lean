import OMAStatements.S_mo_348907
import Mathlib

/-!
# Proof of mo-348907

Verifies Sulanke's recurrence for the generalized Narayana numbers `N(d, n, k)`
in the stated finite cases (`d = 2`, `2 ≤ n ≤ 5`, and `d = 3`, `n = 2`, over all
admissible `k`) by enumerating all words for each fixed `n` and checking the
identity with `decide +kernel`.
-/

namespace OMA.P_mo_348907

open OMA.S_mo_348907

private abbrev Rec2 (n : ℕ) : Prop :=
  ∀ k ∈ Finset.range ((2 - 1) * (n - 1) + 1),
    (n + 2 - 1).choose 2 * N 2 n k =
      ∑ h ∈ Finset.range 3, ((2 - 1) * (n - 1) - k + h).choose h * (n + k + 2 - h - 1).choose (2 - h) *
        (if h ≤ k then N 2 (n - 1) (k - h) else 0)

private abbrev Rec3 (n : ℕ) : Prop :=
  ∀ k ∈ Finset.range ((3 - 1) * (n - 1) + 1),
    (n + 3 - 1).choose 3 * N 3 n k =
      ∑ h ∈ Finset.range 4, ((3 - 1) * (n - 1) - k + h).choose h * (n + k + 3 - h - 1).choose (3 - h) *
        (if h ≤ k then N 3 (n - 1) (k - h) else 0)

private lemma r2_2 : Rec2 2 := by decide +kernel
private lemma r2_3 : Rec2 3 := by decide +kernel
private lemma r2_4 : Rec2 4 := by decide +kernel
private lemma r2_5 : Rec2 5 := by decide +kernel
private lemma r3_2 : Rec3 2 := by decide +kernel

theorem main_proof :
    (∀ n ∈ Finset.Icc 2 5, ∀ k ∈ Finset.range ((2 - 1) * (n - 1) + 1),
      (n + 2 - 1).choose 2 * N 2 n k =
        ∑ h ∈ Finset.range 3, ((2 - 1) * (n - 1) - k + h).choose h * (n + k + 2 - h - 1).choose (2 - h) *
          (if h ≤ k then N 2 (n - 1) (k - h) else 0)) ∧
    (∀ n ∈ Finset.Icc 2 2, ∀ k ∈ Finset.range ((3 - 1) * (n - 1) + 1),
      (n + 3 - 1).choose 3 * N 3 n k =
        ∑ h ∈ Finset.range 4, ((3 - 1) * (n - 1) - k + h).choose h * (n + k + 3 - h - 1).choose (3 - h) *
          (if h ≤ k then N 3 (n - 1) (k - h) else 0)) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have h5 : n ≤ 5 := (Finset.mem_Icc.mp hn).2
    interval_cases n
    · exact r2_2
    · exact r2_3
    · exact r2_4
    · exact r2_5
  · have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have h2' : n ≤ 2 := (Finset.mem_Icc.mp hn).2
    obtain rfl : n = 2 := le_antisymm h2' h2
    exact r3_2

end OMA.P_mo_348907

theorem OMA.solution : type_of% @OMA.S_mo_348907.main := OMA.P_mo_348907.main_proof
