import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1

/-! Step H2: if `a < b` are coprime then `b - a` is coprime to `a * b`,
since `gcd (b - a, a) = gcd (b, a)` and `gcd (b - a, b) = gcd (a, b)`. -/

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1.H2 := by
  intro a b hab hcop
  have hle : a ≤ b := hab.le
  apply Nat.Coprime.mul_right
  · exact (Nat.coprime_sub_self_left hle).2 hcop.symm
  · exact (Nat.coprime_self_sub_left hle).2 hcop
