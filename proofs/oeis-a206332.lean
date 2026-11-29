import OMAStatements.S_oeis_a206332
import Mathlib

open OMA.S_oeis_a206332 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a206332.main) := fun h => by
  have P n (hn : 1 ≤ n) : 1 ≤ A092754 n ∧ A092754 n ≠ 2 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · omega
      · simp [A092754]
      · rw [A092754]
        have := (ih ((n + 2) / 2) (by omega) (by omega)).1
        split_ifs <;> omega
  have h2 : 2 ∈ A206332 := ⟨by norm_num, fun n hn => (P n hn).2⟩
  rw [h] at h2
  simp [word] at h2
