import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R3.H3.R1.H2.R2.H1`

A prime's exponent in `m.factorization` IS `padicValNat`: the two definitions agree at primes, which is
`Nat.factorization_def`. The hypothesis `p.Prime` is exactly what that lemma asks for.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R2.H1 := fun _p m hp => Nat.factorization_def m hp
