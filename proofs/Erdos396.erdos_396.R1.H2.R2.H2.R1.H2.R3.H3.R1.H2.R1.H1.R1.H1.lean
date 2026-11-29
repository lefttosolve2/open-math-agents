import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1

/-!
# Step `Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H2.R1.H1.R1.H1`

Hypothesis `H1` of reduction
`Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H2.R1.H1.R1`: if `p ∣ n - i`, `i < p` and
`i ≤ n`, then the last base-`p` digit of `n` is `i`.

Proof: `n = (n - i) + i` because `i ≤ n`; the first summand is `0` modulo `p` by the
divisibility, and `i % p = i` because `i < p`.

Credit: @trevthom
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1.H1 := by
  intro n p i hip hin hd
  have hn : (n - i) + i = n := by omega
  calc n % p = ((n - i) + i) % p := by rw [hn]
    _ = ((n - i) % p + i % p) % p := Nat.add_mod _ _ _
    _ = i % p := by rw [Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]
    _ = i := Nat.mod_eq_of_lt hip
