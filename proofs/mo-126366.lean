import OMAStatements.S_mo_126366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp ha
  rw [← Nat.totient_prime hp]
  exact Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm
