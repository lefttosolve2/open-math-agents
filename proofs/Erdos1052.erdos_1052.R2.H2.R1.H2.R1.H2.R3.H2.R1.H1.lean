import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R3.H2.R1.H1`

The step is the first unconditional invariant of this branch of the Erdos 1052 reduction tree: for any
`p` and `e`, `1 + p^e` is coprime to `p^e`. Subtracting the second argument from the first leaves 1, and
`Nat.coprime_add_self_left` says exactly that this changes nothing, so the step is `Coprime 1 (p^e)`,
which is `Nat.coprime_one_left`. No arithmetic on `p^e` is used, so the term is the same one that closes
every copy of this leaf in the tree.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R1.H1 :=
  fun p e => (Nat.coprime_add_self_left (m := 1) (n := p ^ e)).mpr (Nat.coprime_one_left (p ^ e))
