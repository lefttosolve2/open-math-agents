import FormalConjectures.Wikipedia.Irrational

-- Reduction Irrational.irrational_eulerMascheroniConstant.R1 of the irrationality
-- of the Euler-Mascheroni constant.
-- Credit: @PetrouilFan

/-!
H1 asserts that Euler's constant is transcendental, a strictly stronger open
statement than its irrationality (only the weaker disjunction with the Gompertz
constant is known). H2 is a complete proof: Mathlib's `Transcendental.irrational`
maps transcendence to irrationality. The whole open content sits in H1; the
bridge is proved here and no bookkeeping or case split is used.
-/

namespace OMA.R_Irrational_irrational_eulerMascheroniConstant_R1

def H1 : Prop := Transcendental ℚ Real.eulerMascheroniConstant

def H2 : Prop :=
  Transcendental ℚ Real.eulerMascheroniConstant → Irrational Real.eulerMascheroniConstant

lemma transfer_is_proved : H2 := by
  intro h
  exact h.irrational

theorem main : H1 → H2 → type_of% @Irrational.irrational_eulerMascheroniConstant := by
  intro h1 h2
  exact h2 h1

end OMA.R_Irrational_irrational_eulerMascheroniConstant_R1
