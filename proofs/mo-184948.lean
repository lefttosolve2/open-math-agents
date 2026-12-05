import OMAStatements.S_mo_184948

open OMA.S_mo_184948
open scoped BigOperators

private theorem rankBound {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (p : (coverGraph n).Walk u v) : inversions v ≤ inversions u + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have habs : covers a b ∨ covers b a := h
    rw [SimpleGraph.Walk.length_cons]
    rcases habs with h | h <;> have := h.2 <;> omega

private theorem ascends_iff {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (p : (coverGraph n).Walk u v) :
    ascends p ↔ inversions v = inversions u + p.length := by
  induction p with
  | nil => simp [ascends]
  | @cons a b c h p ih =>
    have habs : covers a b ∨ covers b a := h
    simp only [ascends, SimpleGraph.Walk.length_cons, ih]
    constructor
    · rintro ⟨hab, hc⟩
      have := hab.2
      omega
    · intro hc
      rcases habs with hab | hba
      · refine ⟨hab, ?_⟩
        have := hab.2
        omega
      · have := hba.2
        have := rankBound p
        omega

theorem OMA.solution : type_of% @OMA.S_mo_184948.main := by
  classical
  intro n u v h
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun p => (ascends_iff p).trans ?_)
  have hr : inversions u + (inversions v - inversions u) = inversions v := by omega
  constructor
  · intro hp
    exact Nat.add_left_cancel (hp.symm.trans hr.symm)
  · intro hp
    exact hr.symm.trans (congrArg (inversions u + ·) hp.symm)
