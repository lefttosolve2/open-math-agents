-- Upstream: statements/mo-364892.lean (declaration OMA.S_mo_364892.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_364892
import Mathlib

open OMA.S_mo_364892

theorem OMA.solution : type_of% @OMA.S_mo_364892.main := by
  have hA : ∀ n : Nat, twistAlex n (-1) = -((4 * n + 1 : Nat) : Int) := by
    intro n; simp only [twistAlex, alexPoly, det2]; push_cast; ring
  refine ⟨fun n hn => ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨fun b1 b2 h1 h2 => by omega,
    fun w bC h1 h2 => by have := Nat.mul_le_mul h1 h2; omega⟩,
    ⟨fun n t => ?_, fun n => ⟨?_, hA n⟩, fun r s hr hrs => ?_, fun t => ?_,
      fun n hn => ?_, ?_⟩⟩
  · simp only [twistP]; push_cast; ring
  · simp only [twistP]
    rw [Nat.gcd_comm, Nat.gcd_rec, show (4 * n + 1) % 2 = 1 by omega]
    simp
  · simp only [twistP]; omega
  · simp only [twistP]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [twistP]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [twistAlex, alexPoly, det2]; ring
  · simp only [twistAlex, alexPoly, det2]; ring
  · constructor
    · intro h
      have ha : r - 1 = 1 := by
        by_contra hne
        have h3 : 2 ≤ r - 1 := by omega
        have h4 : 2 ≤ s - 1 := by omega
        have := Nat.mul_le_mul h3 h4
        omega
      rw [ha, one_mul] at h
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  · simp only [trefoilAlex, alexPoly, det2]; ring
  · have h2 : trefoilAlex (-1) = 3 := by simp only [trefoilAlex, alexPoly, det2]; norm_num
    rw [h2, hA]; push_cast; omega
  · refine ⟨rfl, ?_, rfl, ?_⟩
    · rw [hA]; norm_num
    · rw [hA]; norm_num
