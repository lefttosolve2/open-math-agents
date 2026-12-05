import OMAStatements.S_mo_342379

namespace OMA.P_mo_342379

open OMA.S_mo_342379

theorem solution : ∀ ε a b c d : ℝ, 0 ≤ ε → ε < 1 / 2 →
    |1 - a * c| ≤ ε → |a * d| ≤ ε → |b * c| ≤ ε → |1 - b * d| ≤ ε → False := by
  intro ε a b c d hε0 hε1 h1 h2 h3 h4
  have hac : 1 - ε ≤ a * c := by linarith [(abs_le.mp h1).2]
  have hbd : 1 - ε ≤ b * d := by linarith [(abs_le.mp h4).2]
  have hprod1 : (1 - ε) ^ 2 ≤ (a * c) * (b * d) := by nlinarith
  have had_le : a * d ≤ ε := (abs_le.mp h2).2
  have had_ge : -ε ≤ a * d := (abs_le.mp h2).1
  have hbc_le : b * c ≤ ε := (abs_le.mp h3).2
  have hbc_ge : -ε ≤ b * c := (abs_le.mp h3).1
  have hprod2 : (a * d) * (b * c) ≤ ε ^ 2 := by
    have hsq : ((a * d) * (b * c)) ^ 2 ≤ (ε ^ 2) ^ 2 := by nlinarith
    nlinarith
  have heq : (a * c) * (b * d) = (a * d) * (b * c) := by ring
  nlinarith

end OMA.P_mo_342379

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := OMA.P_mo_342379.solution
