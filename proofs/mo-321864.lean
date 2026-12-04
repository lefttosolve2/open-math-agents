import OMAStatements.S_mo_321864

-- Problem: mo-321864
-- Upstream: formal-conjectures statements/mo-321864.lean (declaration OMA.S_mo_321864.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Everything lives in ZMod 3, so injectivity and the conjugation identity are kernel-decided; the order is 3 by orderOf_eq_prime (action^3 = 1, action /= 1).
-/

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
