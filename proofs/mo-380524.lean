import OMAStatements.S_mo_380524

-- Problem: mo-380524
-- Upstream: formal-conjectures statements/mo-380524.lean (declaration OMA.S_mo_380524.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (a b)^2 = 1 would make a b = b a, so the order is 4.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have hne : ¬ (a * b) ^ 2 = 1 := by
    intro h2
    apply hab
    have ha' : a⁻¹ = a := by rw [inv_eq_iff_mul_eq_one, ← sq, ha]
    have hb' : b⁻¹ = b := by rw [inv_eq_iff_mul_eq_one, ← sq, hb]
    have e : a * b = (a * b)⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← sq, h2]
    rw [e, mul_inv_rev, ha', hb']
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using hne) (by simpa using h4)
  simpa using this
