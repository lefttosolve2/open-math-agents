import OMAReductions.R_oeis_a060035_R1_H2_R1

set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a060035_R1_H2_R1.H1 := by
  have h : ∀ n < 149, 48 < n → 2 ∈ Nat.digits 3 (2 ^ n) := by decide +kernel
  exact fun n a b => h n (by omega) a
