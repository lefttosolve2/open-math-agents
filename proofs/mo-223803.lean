import OMAStatements.S_mo_223803

-- Problem: Mirimanoff's congruence for small primes (MathOverflow 223803)
-- Upstream: statements/mo-223803.lean (declaration OMA.S_mo_223803.main)
-- Proof: finite computation in (ZMod p)[X] for p = 5, 7, 11, 13 (expand the sums, ring_nf,
-- reduce the coefficients modulo p).

namespace OMA.P223803

open Polynomial OMA.S_mo_223803

set_option maxHeartbeats 4000000 in
theorem rel_5 : MirRel 5 := by
  unfold MirRel mir
  rw [show Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} by decide]
  simp [Finset.sum_insert]
  norm_num
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

set_option maxHeartbeats 4000000 in
theorem rel_7 : MirRel 7 := by
  unfold MirRel mir
  rw [show Finset.Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} by decide]
  simp [Finset.sum_insert]
  norm_num
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

set_option maxHeartbeats 4000000 in
theorem rel_11 : MirRel 11 := by
  unfold MirRel mir
  rw [show Finset.Icc 1 (11 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  simp [Finset.sum_insert]
  norm_num
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

set_option maxHeartbeats 4000000 in
theorem rel_13 : MirRel 13 := by
  unfold MirRel mir
  rw [show Finset.Icc 1 (13 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide]
  simp [Finset.sum_insert]
  norm_num
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

end OMA.P223803

theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact OMA.P223803.rel_5
  · exact OMA.P223803.rel_7
  · exact OMA.P223803.rel_11
  · exact OMA.P223803.rel_13
