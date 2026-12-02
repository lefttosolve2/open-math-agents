import OMAStatements.S_oeis_a213686
import Mathlib

open OMA.S_oeis_a213686

theorem OMA.solution : type_of% @OMA.S_oeis_a213686.main := by
  intro k t
  have hpNat : 0 < esValue k t := by
    unfold esValue
    omega
  have haNat : 0 < firstDenominator k t := by
    unfold firstDenominator
    omega
  refine ⟨hpNat, haNat, ?_⟩
  have hbNat : 0 < factorB k := by
    unfold factorB
    omega
  have hcNat : 0 < factorC k t := by
    unfold factorC
    omega
  have hp : ((esValue k t : ℚ)) ≠ 0 := by exact_mod_cast (ne_of_gt hpNat)
  have ha : ((firstDenominator k t : ℚ)) ≠ 0 := by exact_mod_cast (ne_of_gt haNat)
  have hb : ((factorB k : ℚ)) ≠ 0 := by exact_mod_cast (ne_of_gt hbNat)
  have hc : ((factorC k t : ℚ)) ≠ 0 := by exact_mod_cast (ne_of_gt hcNat)
  field_simp [hp, ha, hb, hc]
  unfold esValue firstDenominator factorB factorC
  push_cast
  ring
