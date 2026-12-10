import OMAReductions.R_oeis_a348319_R1_H2_R1

set_option maxRecDepth 4096 in
private theorem bounded_power_digits :
    ∀ (base : Fin 11) (exponent : Fin 21),
      1 < base.val → 7 ≤ exponent.val →
      let digits := Nat.digits 10 (base.val ^ exponent.val)
      digits ≠ digits.reverse := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a348319_R1_H2_R1.H1 := by
  intro base exponent hBase hBaseBound hExponent hExponentBound
  exact bounded_power_digits ⟨base, Nat.lt_succ_of_le hBaseBound⟩
    ⟨exponent, Nat.lt_succ_of_le hExponentBound⟩ hBase hExponent
