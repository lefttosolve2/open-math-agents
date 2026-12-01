import OMAReductions.R_oeis_a236374_R1

/-! A certificate for the finite part of Sun's totient conjecture.
Entry i gives a witness k for n = 32 + i. The Lean kernel checks both
the divisibility condition and the primality condition for every entry. -/

namespace TotientWitnesses

open OMA.S_oeis_a236374

def witnesses : List ℕ :=
  [8, 13, 1, 2, 4, 3, 4, 22, 6, 21, 12, 3, 4, 1,
   2, 23, 28, 8, 15, 1, 2, 12, 6, 2, 22, 42, 7, 11,
   5, 16, 22, 3, 4, 10, 6, 1, 2, 4, 22, 6, 16, 9,
   23, 7, 20, 9, 14, 27, 5, 17, 14, 8, 44, 10, 16, 5,
   16, 9, 8, 18, 10, 5, 12, 6, 8, 17, 10, 15, 12]

private def numerator (n k : ℕ) : ℕ :=
  4 * Nat.totient k + Nat.totient (n - k)

/-- Only four integer values of m are needed throughout the interval. -/
private def allowed (v : ℕ) : Prop := v = 24 ∨ v = 56 ∨ v = 96 ∨ v = 120

private theorem good_of_allowed {n k : ℕ} (h : allowed (numerator n k)) : Good n k := by
  unfold allowed numerator at h
  unfold Good
  rcases h with h | h | h | h <;> rw [h]
  · exact ⟨by decide, (show Nat.Prime 7 by norm_num)⟩
  · exact ⟨by decide, (show Nat.Prime 383 by norm_num)⟩
  · exact ⟨by decide, (show Nat.Prime 8191 by norm_num)⟩
  · exact ⟨by decide, (show Nat.Prime 131071 by norm_num)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem checked : ∀ i : Fin 69,
    let n := 32 + i.val
    let k := witnesses.getD i.val 0
    0 < k ∧ k < n ∧ Good n k := by
  intro i
  have arith : let n := 32 + i.val
               let k := witnesses.getD i.val 0
               0 < k ∧ k < n ∧ allowed (numerator n k) := by
    unfold allowed
    fin_cases i <;> decide
  exact ⟨arith.1, arith.2.1, good_of_allowed arith.2.2⟩

end TotientWitnesses

open TotientWitnesses in
theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n hmax hmin
  let i : Fin 69 := ⟨n - 32, by omega⟩
  have hi : 32 + i.val = n := by dsimp [i]; omega
  refine ⟨witnesses.getD i.val 0, ?_⟩
  simpa only [hi] using checked i
