import OMAStatements.S_mo_483445

open Complex OMA.S_mo_483445

theorem OMA.solution : type_of% @OMA.S_mo_483445.main := by
  intro h
  let p : Fin 2 → ℕ := ![3, 2]
  let a : Fin 2 → ℕ := ![2, 1]
  let L : Fin 2 → ℤ := ![1, 0]
  have hp : ∀ j, (p j).Prime ∧ 0 < a j := by
    intro j
    fin_cases j <;> decide
  have hinj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have he := h 2 p a L 1 hp hinj
  simp [Fin.prod_univ_two, Fin.sum_univ_two, p, a, L, localC, localD, primePower] at he
  have hf : (2 : ℂ) * ↑Real.pi * I * (3 * 2) * (3 ^ (2 : ℕ))⁻¹ -
      2 * ↑Real.pi * I * (3 : ℂ)⁻¹ = 2 * ↑Real.pi * I * (1 : ℕ) / 3 := by ring
  have hz := exp_eq_exp_iff_exp_sub_eq_one.mp he
  rw [hf] at hz
  have hdiv := (exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 3) (by decide)).1 hz
  exact (by decide : ¬ 3 ∣ 1) hdiv
