import OMAReductions.R_oeis_a339624_R1_H2_R1_H3_R1

-- Keep the actual bases and exponents throughout the finite check.
open OMA.S_oeis_a339624
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H3_R1.H2 := by
  have h : ∀ n < 26, 1 < n → ∀ k < 41, 23 ≤ k → ¬ Pal (n^k) := by
    unfold Pal
    decide +kernel
  intro n k a b c d
  exact h n (by omega) a k (by omega) c
