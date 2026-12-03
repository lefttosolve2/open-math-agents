import OMAStatements.S_mo_184948

namespace OMA.X_mo_184948

open OMA.S_mo_184948

lemma rank_walk {n : ℕ} {u v : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk u v) :
    inversions v ≤ inversions u + p.length ∧
      (ascends p ↔ inversions v = inversions u + p.length) := by
  induction p with
  | nil => simp [ascends]
  | @cons a b c hab p ih =>
    have hstep : covers a b ∨ covers b a := hab
    change inversions c ≤ inversions a + (p.length + 1) ∧
      ((covers a b ∧ ascends p) ↔ inversions c = inversions a + (p.length + 1))
    rcases ih with ⟨hle, heq⟩
    rcases hstep with hab | hba
    · have hu := hab.2
      refine ⟨by omega, ?_⟩
      rw [and_iff_right hab, heq]
      omega
    · have hd := hba.2
      refine ⟨by omega, ?_⟩
      constructor
      · rintro ⟨hab, _⟩
        have hu := hab.2
        omega
      · intro he
        omega

lemma count_ascending (n : ℕ) (u v : Equiv.Perm (Fin n))
    (h : inversions u ≤ inversions v) :
    letI : DecidableRel (coverGraph n).Adj := Classical.decRel _
    Nat.card {p : (coverGraph n).Walk u v // ascends p} =
      ((coverGraph n).adjMatrix ℕ ^ (inversions v - inversions u)) u v := by
  classical
  let : DecidableRel (coverGraph n).Adj := Classical.decRel _
  change Nat.card {p : (coverGraph n).Walk u v // ascends p} =
    ((coverGraph n).adjMatrix ℕ ^ (inversions v - inversions u)) u v
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  refine (rank_walk p).2.trans ?_
  change (inversions v = inversions u + p.length) ↔ p.length = inversions v - inversions u
  omega

end OMA.X_mo_184948

theorem OMA.solution : type_of% @OMA.S_mo_184948.main := by
  exact OMA.X_mo_184948.count_ascending
