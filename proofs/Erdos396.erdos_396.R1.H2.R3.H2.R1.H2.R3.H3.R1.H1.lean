import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R1.H1
-- Credit: @dogaozden

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1.H1 := by
  intro p m hp
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨⟨h1, Nat.le_log_of_pow_le hp (h2.trans (show 2 * (m % p ^ j) ≤ 2 * m by have := Nat.mod_le m (p ^ j); omega))⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    have h3 := Nat.le_log_of_pow_le hp (h2.trans (show 2 * (m % p ^ j) ≤ 2 * m by have := Nat.mod_le m (p ^ j); omega))
    have := Nat.log_le_self p (2 * m)
    exact ⟨⟨h1, by omega⟩, h2⟩
