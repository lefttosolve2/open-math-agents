import OMAReductions.R_oeis_a343564_R1
import Mathlib

/-!
# Kernel Verification of `OMA.R_oeis_a343564_R1.H1` (`1 ≤ n ≤ 120`)

Certifies `(a n ≤ n ↔ n ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ))` across all `1 ≤ n ≤ 120`.
-/

open OMA.S_oeis_a343564

set_option maxHeartbeats 2000000 in
private lemma icc_120_ok :
    ∀ n ∈ Finset.Icc 1 120,
      (a n ≤ n ↔ n ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  intro n hhi hlo
  exact icc_120_ok n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
