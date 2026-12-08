import OMAStatements.S_mo_307567

open OMA.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hεle hc h1 h2 h4
  have hsum : (1 + ε) * (a + b) + 2 * c ≤ 2 := by
    nlinarith [h1, h2]
  have hc1 : 0 ≤ 1 - c := by linarith
  have hε3 : 3 * ε ≤ 1 := by linarith
  have hε1 : 0 ≤ 1 - 3 * ε := by linarith
  have hprod : 0 ≤ (1 - c) * (1 - 3 * ε) := mul_nonneg hc1 hε1
  have hε_nonneg : 0 ≤ 2 * ε := by linarith [hε]
  have hmul : 2 * ε * ((1 + ε) * (a + b) + 2 * c) ≤ 2 * ε * 2 := by
    exact mul_le_mul_of_nonneg_left hsum hε_nonneg
  have hleft : 2 * ε * (1 + ε) * (a + b) ≤ 4 * ε * (1 - c) := by
    nlinarith [hmul]
  have hR : 4 * ε * (1 - c) + (1 + ε) * c ≤ 1 + ε := by
    nlinarith [hprod]
  have htarget : (1 + ε) * (2 * ε * (a + b) + c) ≤ 1 + ε := by
    calc
      (1 + ε) * (2 * ε * (a + b) + c)
          = 2 * ε * (1 + ε) * (a + b) + (1 + ε) * c := by ring
      _ ≤ 4 * ε * (1 - c) + (1 + ε) * c := by linarith [hleft]
      _ ≤ 1 + ε := hR
  have hpos : 0 < 1 + ε := by linarith [hε]
  have hp_le : 2 * ε * (a + b) + c ≤ 1 := by
    nlinarith [htarget, hpos]
  have h4' : 2 ≤ 2 * ε * (a + b) + c := by
    nlinarith [h4]
  linarith [hp_le, h4']
