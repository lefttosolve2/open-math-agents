import OMAReductions.R_oeis_a252477_R1_H2_R1
import Mathlib

/-!
# oeis-a252477.R1.H2.R1.H2: a prime within 14 above every prime in [52, 188]

The finite band is one bounded Finset statement, checked in the kernel.
-/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a252477_R1_H2_R1.H2 := by
  intro x h1 h2 hp
  have key : ∀ x ∈ Finset.Icc 52 188, ∃ q ∈ Finset.Icc (x + 1) (x + 14), q.Prime := by
    decide +kernel
  obtain ⟨q, hq, hqp⟩ := key x (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
  exact ⟨q, hqp, by omega, by omega⟩
