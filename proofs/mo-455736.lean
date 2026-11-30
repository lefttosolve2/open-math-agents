import OMAStatements.S_mo_455736

-- Problem: mo-455736
-- Upstream: formal-conjectures statements/mo-455736.lean (declaration OMA.S_mo_455736.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. p mod 3: residue 1 makes 3 divide 2p+1, residue 2 makes 3 divide 2p-1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hm hpl
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · right
    omega
  · exfalso
    have h3 : 3 ∣ 2 * p + 1 := by omega
    have := Nat.Prime.eq_one_or_self_of_dvd hpl 3 h3
    omega
  · left
    have h3 : 3 ∣ 2 * p - 1 := by omega
    have := Nat.Prime.eq_one_or_self_of_dvd hm 3 h3
    omega
