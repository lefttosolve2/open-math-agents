import Mathlib

/-!
# Counts of integer sets with a nonempty subset summing to `b`

Source: https://mathoverflow.net/questions/150524
-- Credit: @max-otc

Claim (data from Aaron Meyerowitz's answer): choose an `n`-element set of distinct
integers from the open interval `(-2^n, 2^n)`, all sets equally likely.
* For `n = 2` there are 21 sets, and the numbers of them having a nonempty subset
  with sum `b = 0, 1, 2, 3` are `9, 8, 7, 7`.
* For `n = 3` there are 455 sets, and the numbers of them having a nonempty subset
  with sum `b = 0, 1, ..., 7` are `193, 175, 164, 163, 151, 149, 137, 134`.
-/

namespace OMA.S_mo_150524

open Finset

/-- The integers in the open interval `(-2^n, 2^n)`. -/
def pool (n : ℕ) : Finset ℤ := Finset.Ioo (-(2 : ℤ) ^ n) ((2 : ℤ) ^ n)

/-- All `n`-element sets of distinct integers from the pool. -/
def samples (n : ℕ) : Finset (Finset ℤ) := (pool n).powersetCard n

/-- Some nonempty subset of `s` has sum `b`. -/
def hasSubsetSum (b : ℤ) (s : Finset ℤ) : Prop :=
  ∃ t ∈ s.powerset, t.Nonempty ∧ ∑ x ∈ t, x = b

instance (b : ℤ) : DecidablePred (hasSubsetSum b) := fun s => by
  unfold hasSubsetSum; infer_instance

/-- Number of samples that have a nonempty subset summing to `b`. -/
def countHit (n : ℕ) (b : ℤ) : ℕ := ((samples n).filter (hasSubsetSum b)).card

theorem main :
    (samples 2).card = 21 ∧
    (samples 3).card = 455 ∧
    (List.range 4).map (fun b : ℕ => countHit 2 (b : ℤ)) = [9, 8, 7, 7] ∧
    (List.range 8).map (fun b : ℕ => countHit 3 (b : ℤ))
      = [193, 175, 164, 163, 151, 149, 137, 134] := by
  sorry

end OMA.S_mo_150524
