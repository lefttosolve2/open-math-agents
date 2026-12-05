import OMAStatements.S_mo_184948
import Mathlib

open OMA.S_mo_184948

-- Every edge of the cover graph changes the inversion number by exactly one, so a walk
-- ascends at every step iff its length equals the difference of the inversion numbers.
theorem OMA.walk_aux {n : ℕ} {a b : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk a b) :
    inversions b ≤ inversions a + p.length ∧
    (ascends p ↔ inversions b = inversions a + p.length) := by
  induction p with
  | nil => simp [ascends]
  | @cons x y z h p ih =>
    have hadj : covers x y ∨ covers y x := h
    have hasc : ascends (SimpleGraph.Walk.cons h p) ↔ (covers x y ∧ ascends p) := Iff.rfl
    rw [SimpleGraph.Walk.length_cons, hasc]
    obtain ⟨ih1, ih2⟩ := ih
    rcases hadj with hc | hc
    · have h1 := hc.2
      refine ⟨by omega, ?_⟩
      constructor
      · rintro ⟨_, hp⟩
        have := ih2.1 hp
        omega
      · intro hh
        exact ⟨hc, ih2.2 (by omega)⟩
    · have h1 := hc.2
      refine ⟨by omega, ?_⟩
      constructor
      · rintro ⟨hc', _⟩
        have := hc'.2
        omega
      · intro hh
        omega

theorem OMA.solution : type_of% @OMA.S_mo_184948.main := by
  intro n u v hle
  letI : DecidableRel (coverGraph n).Adj := Classical.decRel _
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun p =>
    (show ascends p ↔ p.length = inversions v - inversions u from by
      have h := OMA.walk_aux p
      constructor
      · intro hp
        have := h.2.1 hp
        omega
      · intro hp
        exact h.2.2 (by omega)))
