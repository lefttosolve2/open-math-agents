import OMAStatements.S_mo_164689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164689.main := by
  intro q a hq ha N
  haveI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨p, hp, hpr, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime a q).mpr ha) N
  exact ⟨p, hp, hpr, (ZMod.natCast_eq_natCast_iff' p a q).mp he⟩
