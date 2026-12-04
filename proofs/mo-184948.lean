import OMAStatements.S_mo_184948
import Mathlib

open OMA.S_mo_184948 in
theorem OMA.mo184948_key {n : ℕ} : ∀ {u v : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk u v),
    (inversions v : ℤ) ≤ inversions u + p.length ∧
      (ascends p ↔ (inversions v : ℤ) = inversions u + p.length)
  | _, _, .nil => by simp [ascends]
  | _, _, .cons (u := a) (v := b) h p => by
      obtain ⟨h1, h2⟩ := OMA.mo184948_key p
      have h' : covers a b ∨ covers b a := h
      simp only [ascends, SimpleGraph.Walk.length_cons]
      by_cases hc : covers a b
      · have e : (inversions b : ℤ) = inversions a + 1 := by exact_mod_cast hc.2
        refine ⟨by push_cast; omega, ?_⟩
        rw [h2]
        push_cast
        constructor
        · rintro ⟨-, hh⟩
          omega
        · intro hh
          exact ⟨hc, by omega⟩
      · have hba : covers b a := h'.resolve_left hc
        have e : (inversions a : ℤ) = inversions b + 1 := by exact_mod_cast hba.2
        refine ⟨by push_cast; omega, ?_⟩
        constructor
        · rintro ⟨hh, -⟩
          exact absurd hh hc
        · intro hh
          push_cast at hh
          omega

open OMA.S_mo_184948 in
theorem OMA.solution : type_of% @OMA.S_mo_184948.main := by
  intro n u v huv
  letI : DecidableRel (coverGraph n).Adj := Classical.decRel _
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun p => ?_)
  rw [(OMA.mo184948_key p).2, Set.mem_setOf_eq]
  omega
