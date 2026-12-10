import OMAReductions.R_oeis_a348319_R1_H2_R1

open OMA.S_oeis_a348319

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem bounded_power_digits :
    ∀ (base : Fin 11) (exponent : Fin 41),
      1 < base.val → 21 ≤ exponent.val →
      let digits := Nat.digits 10 (base.val ^ exponent.val)
      digits ≠ digits.reverse := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a348319_R1_H2_R1.H2 := by
  intro base exponent hBase hBaseBound hExponent hExponentBound
  exact bounded_power_digits ⟨base, Nat.lt_succ_of_le hBaseBound⟩
    ⟨exponent, Nat.lt_succ_of_le hExponentBound⟩ hBase hExponent
