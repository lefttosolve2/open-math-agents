import Mathlib

/-!
# Growth of the largest families of independent binary strings

Source: https://mathoverflow.net/questions/215343

The question asks how the maximum size grows with the window length.
The proposed answer below gives the leading coefficient in the square-logarithmic
growth of its base-two logarithm. The limit concerns positive window lengths;
extending the definitions to zero has no effect on it.
-/

namespace OMA.S_mo_215343

abbrev Word (n : ℕ) := Fin (2 * n - 1) → Bool

/-- Number of ones in the length-`n` window starting at `i`. -/
def windowCount {n : ℕ} (w : Word n) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j =>
    w ⟨i.val + j.val, by
      have hi := i.isLt
      have hj := j.isLt
      omega⟩ = true).card

/-- In each window, each count is at most twice the other. -/
def Match {n : ℕ} (u v : Word n) : Prop :=
  ∀ i : Fin n, windowCount u i ≤ 2 * windowCount v i ∧
    windowCount v i ≤ 2 * windowCount u i

/-- All distinct members of the family fail to match. -/
def Independent {n : ℕ} (S : Finset (Word n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Match u v

/-- Maximum cardinality among all independent families of words. -/
noncomputable def maxSize (n : ℕ) : ℕ := by
  classical
  let words : Finset (Word n) := Finset.univ
  exact (words.powerset.filter (Independent (n := n))).sup Finset.card

theorem main :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 2 (maxSize n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2)
      Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_215343
