import FormalConjectures.Wikipedia.Irrational

-- Reduction Irrational.irrational_e_to_e.R1 of the irrationality of e ^ e.
-- Credit: @PetrouilFan

/-!
H1 is the transcendence of e ^ e, the named open problem
`Transcendental.exp_exp_transcendental` (Schanuel-level strength). It is strictly
stronger than the target irrationality. H2 is a complete proof: Mathlib's
`Transcendental.irrational` turns transcendence into irrationality. The difficulty
of the original problem is therefore isolated entirely on H1; no case split or
bookkeeping device is used.
-/

namespace OMA.R_Irrational_irrational_e_to_e_R1

def H1 : Prop := Transcendental ℚ ((Real.exp 1 : ℝ) ^ (Real.exp 1 : ℝ))

def H2 : Prop :=
  Transcendental ℚ ((Real.exp 1 : ℝ) ^ (Real.exp 1 : ℝ)) →
    Irrational ((Real.exp 1 : ℝ) ^ (Real.exp 1 : ℝ))

lemma transfer_is_proved : H2 := by
  intro h
  exact h.irrational

theorem main : H1 → H2 → type_of% @Irrational.irrational_e_to_e := by
  intro h1 h2
  exact h2 h1

end OMA.R_Irrational_irrational_e_to_e_R1
