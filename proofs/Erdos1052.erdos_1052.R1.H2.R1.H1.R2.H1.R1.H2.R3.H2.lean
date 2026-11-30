import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3

/-!
# Solution to `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H2`

Hypothesis `H2` of this reduction asks for a proof that `1 + p ^ e` is coprime
to `p ^ e` for all natural numbers `p` and `e`.

This is elementary: any common divisor of `1 + p ^ e` and `p ^ e` also divides
their difference `1`.  In Mathlib this is expressed by `Nat.coprime_add_self_left`
(`Nat.Coprime (m + n) n <-> Nat.Coprime m n`) applied with `m = 1`, together with
`Nat.coprime_one_left_iff` (`Nat.Coprime 1 n <-> True`).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H2 :=
  fun p e => Nat.coprime_add_self_left.mpr ((Nat.coprime_one_left_iff (p ^ e)).mpr trivial)
