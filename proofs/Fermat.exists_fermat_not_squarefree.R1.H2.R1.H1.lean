import OMAReductions.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1
import Mathlib

-- Step Fermat.exists_fermat_not_squarefree.R1.H2.R1.H1: hypothesis H1 of reduction Fermat.exists_fermat_not_squarefree.R1.H2.R1

/-!
# Fermat.exists_fermat_not_squarefree.R1.H2.R1.H1

Bridge: with `p = m * 2 ^ (n + 2) + 1` and `A = 2 ^ (m * 2 ^ (n + 1))` we have `2 ^ (p - 1) = A ^ 2`,
and `A - 1 ∣ A ^ 2 - 1`, so `p ^ 2 ∣ A - 1` gives `p ^ 2 ∣ 2 ^ (p - 1) - 1`.
-/

theorem OMA.solution : OMA.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1.H1 := by
  rintro ⟨n, m, -, -, hp, hdvd, hsq⟩
  refine ⟨n, m * 2 ^ (n + 2) + 1, hp, by unfold Nat.fermatNumber; exact hdvd, ?_⟩
  have e : m * 2 ^ (n + 2) + 1 - 1 = (m * 2 ^ (n + 1)) * 2 := by
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rw [e, pow_mul]
  exact hsq.trans (by simpa using Nat.sub_dvd_pow_sub_pow (x := 2 ^ (m * 2 ^ (n + 1))) (y := 1) (n := 2))
