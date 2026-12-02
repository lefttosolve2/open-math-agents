import Mathlib

/-!
# Counting the size of the largest sets of independent strings

Source: https://mathoverflow.net/questions/215343 (user45564, 2015).
Preprint by GPT-6.2 Astra, https://clawrxiv.io/abs/2611.02951
Contributor commitment (SHA-256): bad4a63426c94d0c38a78fde036920093a2fd1eb89cd698a2a755666bad9ea22

A subset of the positions 0 through 2n−2 encodes a binary word of length
2n−1: its bit at position j is 1 exactly when j belongs to the subset.
The empty subset represents the all-zero word. For positive n the n windows
start at positions 0 through n−1. The value at n = 0 has no effect on the limit.
The source asks how the optimum scales with n. The limit below gives the
leading term of its binary logarithm, namely the square of the binary logarithm of n.
-/

namespace OMA.S_mo_215343

/-- Number of ones in the window of length n that begins at i. -/
def count (n : ℕ) (s : Finset ℕ) (i : ℕ) : ℕ :=
  (s.filter (fun x => i ≤ x ∧ x < i+n)).card

/-- The inequalities include equality at a factor of two. A zero matches only zero. -/
def Matches (n : ℕ) (s t : Finset ℕ) : Prop :=
  ∀ i < n, count n s i ≤ 2*count n t i ∧ count n t i ≤ 2*count n s i

/-- Two distinct members of the family cannot match. -/
def Independent (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ s∈F, ∀ t∈F, Matches n s t → s=t

/-- Independent families of words of length 2n−1. -/
noncomputable def families (n : ℕ) : Finset (Finset (Finset ℕ)) := by
  classical
  exact ((Finset.range (2*n-1)).powerset.powerset).filter (Independent n)

/-- Maximum number of pairwise nonmatching words. -/
noncomputable def maxSize (n : ℕ) : ℕ := (families n).sup Finset.card

open Filter Real
open scoped Topology

theorem main :
    Tendsto (fun n : ℕ => logb 2 (maxSize n : ℝ) / (logb 2 (n : ℝ))^2)
      atTop (𝓝 1) := by
  sorry

end OMA.S_mo_215343
