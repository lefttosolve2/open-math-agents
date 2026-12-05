import OMAStatements.S_mo_342379

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d he hε ha hab hba hb
  have h1 : 1 - ε ≤ a * c := by linarith [(abs_le.mp ha).2]
  have h2 : 1 - ε ≤ b * d := by linarith [(abs_le.mp hb).2]
  have hp : 0 ≤ 1 - ε := by linarith
  have hd := mul_le_mul h1 h2 hp (hp.trans h1)
  have ho := mul_le_mul hab hba (abs_nonneg _) he
  rw [← abs_mul] at ho
  have hprod : a * d * (b * c) = a * c * (b * d) := by ring
  rw [hprod] at ho
  linarith only [hd, (le_abs_self _).trans ho, hε]
