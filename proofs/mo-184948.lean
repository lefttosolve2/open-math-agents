import OMAStatements.S_mo_184948
import Mathlib

/-!
Powers of the adjacency matrix count walks of a given length. Along any walk of the cover graph
the inversion number changes by exactly one at each step, so a walk from u to v is ascending
exactly when its length equals inversions v - inversions u.
-/

open OMA.S_mo_184948 in
theorem OMA.solution : type_of% @OMA.S_mo_184948.main := by
  intro n u v huv
  have F1 : ∀ {a b : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk a b),
      ascends p → inversions a + p.length = inversions b := by
    intro a b p
    induction p with
    | nil => intro _; rfl
    | cons h q ih =>
      intro hp
      obtain ⟨hc, hq⟩ := hp
      have h1 := ih hq
      have h2 := hc.2
      rw [SimpleGraph.Walk.length_cons]
      omega
  have F2 : ∀ {a b : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk a b),
      inversions b ≤ inversions a + p.length := by
    intro a b p
    induction p with
    | nil => exact le_refl _
    | cons h q ih =>
      rw [SimpleGraph.Walk.length_cons]
      rcases h with h | h <;> have := h.2 <;> omega
  have F3 : ∀ {a b : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk a b),
      inversions a + p.length = inversions b → ascends p := by
    intro a b p
    induction p with
    | nil => intro _; trivial
    | @cons a c b h q ih =>
      intro he
      rw [SimpleGraph.Walk.length_cons] at he
      have key : covers a c := by
        rcases h with h | h
        · exact h
        · exfalso
          have h1 := h.2
          have h2 := F2 q
          omega
      have h3 := key.2
      exact ⟨key, ih (by omega)⟩
  let _ : DecidableRel (coverGraph n).Adj := Classical.decRel _
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p =>
    (⟨fun hp => by have := F1 p hp; omega, fun hp => F3 p (by omega)⟩ :
      ascends p ↔ p.length = inversions v - inversions u))
