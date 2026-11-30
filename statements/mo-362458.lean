import Mathlib

/-!
# Random walk with cyclic randomness

Source: https://mathoverflow.net/questions/362458

The period law may depend on the string length and is the same for every
string of that length.
Given the period, the Boolean hash functions are independent and uniform.
The polylogarithmic scale means a positive power of the logarithm up to
constant factors.
-/

namespace OMA.S_mo_362458

open BigOperators

/-- The string prefix length after the first `t` updates. The first update
uses time 1, and the state after `t` updates is the state at time `t + 1`.
The positive period is `r + 1`. -/
def processedAfter {n r : ℕ} (s : Fin n → Bool)
    (h : Fin (r + 1) → Bool → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
      let i := processedAfter s h t
      if hi : i < n then
        if h ⟨(t + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ (s ⟨i, hi⟩) then
          i + 1
        else
          i
      else
        i

/-- The walk first reaches the end after `t` updates. -/
def StopsAfter {n r : ℕ} (s : Fin n → Bool)
    (h : Fin (r + 1) → Bool → Bool) (t : ℕ) : Prop :=
  IsLeast {u : ℕ | processedAfter s h u = n} t

/-- Draw a period from `p` (index `r` represents period `r.val + 1`), then
draw a uniform hash family for that period. -/
noncomputable def walkProbability {R : ℕ} (p : PMF (Fin R))
    (event : (r : Fin R) → (Fin (r.val + 1) → Bool → Bool) → Prop) : ℝ := by
  classical
  exact ∑ r : Fin R, (p r).toReal *
    (((Finset.univ.filter (event r)).card : ℝ) /
      (Fintype.card (Fin (r.val + 1) → Bool → Bool) : ℝ))

/-- The denominator is positive since the family of all-true hash functions
always finishes the walk, for every period. -/
theorem main :
    ∃ (R : ℕ → ℕ) (a b k c C : ℝ) (N : ℕ),
      0 < a ∧ 0 < b ∧ 0 < k ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N ∧
        ∀ n : ℕ, N ≤ n →
          a * (Real.log (n : ℝ)) ^ k ≤ (R n : ℝ) ∧
          (R n : ℝ) ≤ b * (Real.log (n : ℝ)) ^ k ∧
          ∃ p : PMF (Fin (R n)), ∀ s : Fin n → Bool,
            walkProbability p (fun r h =>
              ∃ t : ℕ, StopsAfter s h t ∧ (t + 1) % (r.val + 1) = 0) /
            walkProbability p (fun _ h => ∃ t : ℕ, StopsAfter s h t) ≤
              C / (R n : ℝ) ^ c := by
  sorry

end OMA.S_mo_362458
