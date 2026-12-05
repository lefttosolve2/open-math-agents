import OMAStatements.S_mo_184948

open OMA.S_mo_184948

namespace OMA.P_mo_184948

theorem walk_fact {n : ℕ} : ∀ {a b : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk a b),
    inversions b ≤ inversions a + p.length ∧ inversions a ≤ inversions b + p.length ∧
      (ascends p ↔ inversions b = inversions a + p.length) := by
  intro a b p
  induction p with
  | nil => simp [ascends]
  | @cons a c b h p ih =>
    have h' : covers a c ∨ covers c a := h
    obtain ⟨i1, i2, i3⟩ := ih
    have hs : inversions c ≤ inversions a + 1 ∧ inversions a ≤ inversions c + 1 := by
      rcases h' with h' | h' <;> have := h'.2 <;> omega
    rw [SimpleGraph.Walk.length_cons]
    refine ⟨by omega, by omega, ?_⟩
    have hdef : ascends (SimpleGraph.Walk.cons h p) ↔ covers a c ∧ ascends p := Iff.rfl
    rw [hdef]
    constructor
    · rintro ⟨hc, hp⟩
      have := hc.2
      have := i3.mp hp
      omega
    · intro hlen
      have hc1 : inversions c = inversions a + 1 := by omega
      refine ⟨?_, i3.mpr (by omega)⟩
      rcases h' with h' | h'
      · exact h'
      · have := h'.2
        omega

end OMA.P_mo_184948

theorem OMA.solution : type_of% @OMA.S_mo_184948.main := by
  intro n u v huv
  letI : DecidableRel (coverGraph n).Adj := Classical.decRel _
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  rw [Nat.cast_id, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun p => ?_)
  show ascends p ↔ p.length = inversions v - inversions u
  have := (OMA.P_mo_184948.walk_fact p).2.2
  rw [this]
  omega
