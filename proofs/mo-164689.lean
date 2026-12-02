import OMAStatements.S_mo_164689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164689.main := by
  intro q a hq ha N
  have : NeZero q := ⟨by omega⟩
  obtain ⟨p, hp, hpp, he⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime a q).2 ha) N
  exact ⟨p, hp, hpp, (ZMod.natCast_eq_natCast_iff' p a q).1 he⟩
