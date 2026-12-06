import OMAReductions.R_oeis_a110096_R1
import Mathlib.Tactic

/-!
# Proof of reduction step oeis-a110096.R1.H1

Proves `∀ n : ℕ, 1 ≤ n → n ≤ 8 → 0 < a n` by exhibiting `k = 1605`, for which
`1605 + 2^i` is prime for every `1 ≤ i ≤ 8` (and hence for every `1 ≤ i ≤ n`).
-/

namespace OMA.Proof.oeis_a110096_R1_H1

private lemma valid_1605 (n : ℕ) (hn : n ≤ 8) : OMA.S_oeis_a110096.IsValid n 1605 := by
  refine ⟨by decide, fun i hi => ?_⟩
  simp only [Finset.mem_Icc] at hi
  have hi8 : i ≤ 8 := le_trans hi.2 hn
  have hi1 : 1 ≤ i := hi.1
  interval_cases i <;> norm_num

end OMA.Proof.oeis_a110096_R1_H1

theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  classical
  intro n _ hn8
  have hex : ∃ k : ℕ, OMA.S_oeis_a110096.IsValid n k :=
    ⟨1605, OMA.Proof.oeis_a110096_R1_H1.valid_1605 n hn8⟩
  rw [OMA.S_oeis_a110096.a]
  split_ifs
  exact (@Nat.find_spec _ _ ‹∃ k : ℕ, OMA.S_oeis_a110096.IsValid n k›).1
