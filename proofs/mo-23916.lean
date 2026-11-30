import OMAStatements.S_mo_23916
import Mathlib

-- Problem: Modular exponentiation in astronomical large power [closed]
-- Upstream: formal-conjectures statements/mo-23916.lean:0 (declaration OMA.S_mo_23916.main)
-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- 622301 is prime, so the exponent can be reduced modulo its totient 622300 (Euler);
-- the two remaining modular powers are evaluated in ZMod with reduce_mod_char.

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have hφ : Nat.totient 622301 = 622300 := by
    rw [Nat.totient_prime (by norm_num)]
  have hr : 202000 ^ 102007 % 622300 = 86500 := by
    have h : ((202000 ^ 102007 : ℕ) : ZMod 622300) = ((86500 : ℕ) : ZMod 622300) := by
      push_cast
      reduce_mod_char
    rw [ZMod.natCast_eq_natCast_iff'] at h
    simpa using h
  have hc : 113317 ^ 86500 % 622301 = 151627 := by
    have h : ((113317 ^ 86500 : ℕ) : ZMod 622301) = ((151627 : ℕ) : ZMod 622301) := by
      push_cast
      reduce_mod_char
    rw [ZMod.natCast_eq_natCast_iff'] at h
    simpa using h
  rw [Nat.pow_totient_mod (by norm_num) (by norm_num), hφ, hr, hc]
