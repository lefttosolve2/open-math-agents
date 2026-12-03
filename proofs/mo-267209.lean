import OMAStatements.S_mo_267209

-- Problem: Euler characteristic of *hyperbolic* orbifolds
-- Upstream: formal-conjectures statements/mo-267209.lean:0 (declaration OMA.S_mo_267209.main)
-- Credit: @pich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr hsum
  have hp0 : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq0 : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr0 : (0:ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hS : (1:ℚ)/p + 1/q + 1/r = ((q:ℚ)*r + p*r + p*q) / ((p:ℚ)*q*r) := by
    rw [div_add_div _ _ hp0.ne' hq0.ne', div_add_div _ _ (mul_ne_zero hp0.ne' hq0.ne') hr0.ne']
    ring
  have hD : (0:ℚ) < (p:ℚ)*q*r := mul_pos (mul_pos hp0 hq0) hr0
  rw [hS] at hsum ⊢
  rw [div_lt_one hD] at hsum
  have hnat : q*r + p*r + p*q < p*q*r := by
    have h' : (q:ℚ)*r + p*r + p*q < (p:ℚ)*q*r := by linarith
    exact_mod_cast h'
  have main_nat : 42*(q*r+p*r+p*q) ≤ 41*(p*q*r) := by
    rcases (show p = 2 ∨ p = 3 ∨ 4 ≤ p by omega) with rfl | rfl | h4
    · rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with rfl | rfl | rfl | h5
      · omega
      · first | omega | nlinarith
      · first | omega | nlinarith
      · nlinarith [Nat.mul_le_mul_right r h5, Nat.mul_le_mul_right q (le_trans h5 hqr)]
    · rcases (show q = 3 ∨ 4 ≤ q by omega) with rfl | h4q
      · first | omega | nlinarith
      · nlinarith [Nat.mul_le_mul_right r h4q, Nat.mul_le_mul_right q (le_trans h4q hqr)]
    · nlinarith [Nat.mul_le_mul_right r hpq, Nat.mul_le_mul_right q (le_trans hpq hqr),
        Nat.mul_le_mul_right (q*r) h4, Nat.zero_le (q*r)]
  have hle : ((q:ℚ)*r + p*r + p*q) / ((p:ℚ)*q*r) ≤ 41/42 := by
    rw [div_le_iff₀ hD]
    have h42 : (42:ℚ)*(q*r+p*r+p*q) ≤ 41*(p*q*r) := by exact_mod_cast main_nat
    linarith
  linarith
