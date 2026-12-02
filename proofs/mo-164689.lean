import OMAStatements.S_mo_164689
import Mathlib

open OMA.S_mo_164689 

theorem OMA.solution : type_of% @OMA.S_mo_164689.main := by
  intro q a hq ha N
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨p, hpN, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := q) (a := (a : ZMod q))
    ((ZMod.unitOfCoprime a ha).isUnit) N
  exact ⟨p, hpN, hp, (ZMod.natCast_eq_natCast_iff' p a q).mp hpa⟩
