import OMAReductions.R_ABC_abc_R2_H2_R1

-- Step ABC.abc.R2.H2.R1.H1: hypothesis H1 of reduction ABC.abc.R2.H2.R1
-- Credit: @yidakra

theorem OMA.solution : OMA.R_ABC_abc_R2_H2_R1.H1 := by
  intro u v hu huv h
  have hle := Nat.pow_le_pow_left huv.le 4
  have h4 := Nat.Coprime.pow 4 4 h
  have h1 := Nat.Coprime.coprime_dvd_left (dvd_pow_self u four_ne_zero)
    ((Nat.coprime_sub_self_right hle).2 h4)
  have h2 := Nat.Coprime.coprime_dvd_left (dvd_pow_self v four_ne_zero)
    ((Nat.coprime_self_sub_right hle).2 h4.symm)
  have hB := Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left huv four_ne_zero)
  have hu4 := pow_ne_zero 4 hu.ne'
  unfold ABC.radical
  rw [Nat.primeFactors_mul (mul_ne_zero hu4 hB) (pow_ne_zero 4 (hu.trans huv).ne'),
    Nat.primeFactors_mul hu4 hB, Nat.primeFactors_pow _ four_ne_zero,
    Nat.primeFactors_pow _ four_ne_zero, Finset.prod_union (Finset.disjoint_union_left.2
      ⟨h.disjoint_primeFactors, h2.disjoint_primeFactors.symm⟩),
    Finset.prod_union h1.disjoint_primeFactors]
